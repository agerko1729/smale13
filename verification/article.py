"""Check the article's single theorem with Lean 4.35.0 and lean4export 3.1.0.

Usage: python article.py LEAN_BIN LAKE_PACKAGES STRICT_BUILD NEW_OUTPUT_DIR
                         [CHECKER ...] [--export-only] [--reuse]

Run formal/recheck.py first. Set THIRTEEN_UPSTREAM as for that build.
By default all four checkers run. --export-only stops after the statement,
declaration and axiom checks. --reuse requires the same recorded inputs and
exports. Only the external checkers verify the exported proof bodies.
"""
import argparse
from array import array
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

FORMAL = Path(__file__).resolve().parents[1] / "formal"
STATEMENT = "Smale13.Article.Statement"
THEOREM = "Smale13.Article.main"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = ["-j2", "--trust=0", "-DautoImplicit=false", "-DwarningAsError=true"]
CHECKERS = {"leanchecker": ["--from-export"], "lean4lean": ["--import"],
            "leanchecker-paranoid": ["--from-export"], "con-ron": []}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def source(mod):
    return mod.replace(".", "/") + ".lean"


def validate_build(build, lean, provenance, sha):
    """Match recheck.py's completed build to the sources and project binaries."""
    spec = json.loads((build / "build.json").read_text("utf-8"))
    report = (build / "verification.txt").read_text("utf-8")
    lines = set(report.splitlines())
    require(spec["flags"] == FLAGS and spec["lean"] == sha(lean) and
            spec["upstream"] == provenance and provenance in lines and
            "version 4.35.0," in spec["version"] and spec["version"] in lines,
            "Lean, flags or library provenance differs from the strict build")
    expected = {s for s in spec["inputs"] if s.startswith(("Thirteen", "Sextic"))
                and s.endswith(".lean")}
    require({"Thirteen.lean", "Thirteen/Estimate.lean"} <= expected
            and f"in {len(expected)} project modules." in report, "Incomplete build")
    for s in expected | {"lake-manifest.json", "upstream.py", "recheck.py"}:
        digest = spec["inputs"][s]
        require(f"{digest}  {s}" in lines and sha(FORMAL / s) == digest,
                "Changed build input " + s)
    lib = build / "lib"
    files = set()
    for row in (build / "progress.jsonl").read_text("utf-8").splitlines():
        mod, artifacts = json.loads(row)
        path = Path(source(mod))
        require(source(mod) in expected and path.stem + ".olean" in artifacts,
                "Unexpected module or missing output " + mod)
        expected.remove(source(mod))
        for filename, digest in artifacts.items():
            f = lib / path.parent / filename
            require(filename == f.name and f not in files and sha(f) == digest,
                    "Unexpected or changed artifact " + str(f))
            files.add(f)
    require(not expected and files == {f for f in lib.rglob("*") if f.is_file()},
            "Missing modules or unexpected files in the strict build library")


def prepare(root, sources, deps, exe, export, targets):
    root.mkdir()
    env = dict(os.environ, LEAN_ABORT_ON_PANIC="1",
               LEAN_PATH=os.pathsep.join(map(str, [root, *deps])))
    with (root / "compile.log").open("xb") as log:
        for mod, data in sources.items():
            path = Path(source(mod))
            (root / path.parent).mkdir(exist_ok=True, parents=True)
            (root / path).write_bytes(data)
            subprocess.run([exe("lean"), *FLAGS, "-o", path.with_suffix(".olean"), path],
                           env=env, cwd=root, stdout=log, stderr=subprocess.STDOUT, check=True)
    with export.open("xb") as w, (root / "export.log").open("xb") as err:
        subprocess.run([exe("leanexport"), list(sources)[-1], "--", *targets],
                       env=env, cwd=root, stdout=w, stderr=err, check=True)


def unique(items):
    d = dict(items)
    require(len(d) == len(items), "Repeated JSON key")
    return d


def inspect(reference, proof):
    """Compare the prefix exactly, then inspect the single theorem and its closure.

    Name components stay separate. As in paths.py, negative integers in the
    expression graph stand for declarations. Inductive blocks are indivisible.
    """
    size = reference.stat().st_size
    require(0 < size < proof.stat().st_size, "Invalid statement or proof length")
    with reference.open("rb") as a, proof.open("rb") as b:
        for block in iter(lambda: a.read(1 << 20), b""):
            require(block == b.read(len(block)), "Different independent statement prefix")
        require(block.endswith(b"\n"), "Incomplete reference record")

    stmt, thm = (tuple(x.split(".")) for x in (STATEMENT, THEOREM))
    names = [()]
    levels = 1
    nodes = array("i")
    end = -(2**31)
    roots, axioms, prefix = {}, set(), set()
    const_ids, props = set(), set()
    theorem_id = None
    statement_id = None

    def declare(kind, d, group=()):
        nonlocal statement_id, theorem_id
        n = d["name"]
        require(0 < n < len(names) and n not in roots, "Invalid or repeated declaration")
        label = names[n]
        require(not d.get("isUnsafe") and not d.get("isPartial") and
                d.get("safety", "safe") == "safe", "Unsafe or partial declaration " + str(label))
        if label == stmt:
            require(in_prefix and kind == "def" and d["safety"] == "safe" and
                    not d["levelParams"] and d["type"] in props and "value" in d,
                    "Expected a closed statement definition of type Prop")
            statement_id = n
        if label == thm:
            require(not in_prefix and kind == "thm" and not d["levelParams"] and
                    d["type"] in const_ids and "value" in d, "Wrong article theorem type")
            theorem_id = n
        if kind == "axiom":
            axioms.add(label)
        if in_prefix:
            prefix.add(n)
        refs = [d["type"], *(-v for v in group)]
        if "value" in d:
            refs.append(d["value"])
        refs.extend(rule["rhs"] for rule in d.get("rules", []))
        roots[n] = refs

    with proof.open("rb") as data:
        first = next(data)
        meta = json.loads(first, object_pairs_hook=unique)["meta"]
        require(meta["format"]["version"] == "3.1.0" and
                meta["lean"]["version"] == "4.35.0", "Unexpected export header")
        pos = len(first)
        for line in data:
            pos += len(line)
            in_prefix = pos <= size
            row = json.loads(line, object_pairs_hook=unique)
            if "in" in row:
                require(row.pop("in") == len(names), "Nonsequential name index")
                (k, x), = row.items()
                require(k in ("str", "num") and 0 <= x["pre"] < len(names), "Invalid name")
                names.append(names[x["pre"]] + (x["str"] if k == "str" else x["i"],))
            elif "il" in row:
                require(row.pop("il") == levels, "Nonsequential level index")
                (k, x), = row.items()
                require(k in ("param", "succ", "max", "imax"), "Unknown universe level")
                levels += 1
            elif "ie" in row:
                i = row.pop("ie")
                require(3 * i == len(nodes), "Nonsequential expression index")
                (k, x), = row.items()
                if k == "const":
                    if x["name"] == statement_id and x["us"] == []:
                        const_ids.add(i)
                    nodes.extend((-x["name"], end, end))
                elif k == "proj":
                    nodes.extend((x["struct"], -x["typeName"], end))
                elif k == "app":
                    nodes.extend((x["fn"], x["arg"], end))
                elif k == "letE":
                    nodes.extend((x["type"], x["value"], x["body"]))
                elif k in ("lam", "forallE"):
                    nodes.extend((x["type"], x["body"], end))
                elif k in ("bvar", "sort", "natVal", "strVal"):
                    if k == "sort" and x == 0:
                        props.add(i)
                    nodes.extend((end, end, end))
                else:
                    raise ValueError("Unknown expression " + k)
            else:
                (k, x), = row.items()
                if k == "inductive":
                    forms = ("types", "ctors", "recs")
                    group = [d["name"] for form in forms for d in x[form]]
                    for form in forms:
                        for d in x[form]:
                            declare(form, d, group)
                elif k in ("thm", "axiom", "def", "opaque", "quot"):
                    declare(k, x)
                else:
                    raise ValueError("Unknown declaration " + k)

    require(len(set(names)) == len(names), "Repeated name")
    require(statement_id is not None and theorem_id is not None, "Missing statement or theorem")
    require(axioms == {tuple(a.split(".")) for a in AXIOMS}, "Unexpected axioms " + str(axioms))
    # The independent prefix has already matched. Require every additional
    # declaration to be used by the theorem or in a required inductive block.
    seen = bytearray(len(nodes) // 3)
    reached = set(prefix)
    pending = [-theorem_id]
    while pending:
        i = pending.pop()
        if i < 0:
            if -i not in reached:
                reached.add(-i)
                pending.extend(roots[-i])
        elif not seen[i]:
            seen[i] = 1
            for j in range(3 * i, 3 * i + 3):
                if nodes[j] == end:
                    break
                pending.append(nodes[j])
    extra = set(roots) - reached
    require(not extra, "Unrelated declarations " + str([names[n] for n in sorted(extra)[:5]]))
    return len(roots)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("binary", "packages", "build", "out"):
        parser.add_argument(name, type=Path)
    parser.add_argument("checkers", nargs="*", metavar="CHECKER", help=", ".join(CHECKERS))
    parser.add_argument("--export-only", action="store_true")
    parser.add_argument("--reuse", action="store_true")
    args = parser.parse_intermixed_args()
    if args.export_only and args.checkers:
        parser.error("--export-only cannot be combined with checker names")
    checks = [] if args.export_only else (args.checkers or list(CHECKERS))
    if set(checks) - CHECKERS.keys() or len(set(checks)) != len(checks):
        parser.error("Select distinct checkers from " + ", ".join(CHECKERS))
    binary, pkg, build, out = (p.resolve() for p in
                                (args.binary, args.packages, args.build, args.out))
    sys.path.insert(0, str(FORMAL))
    import upstream
    sha = upstream.sha

    def exe(name):
        return binary / (name + (".exe" if os.name == "nt" else ""))

    def log(*args):
        print(*args, flush=True)
        with (out / "report.txt").open("a", encoding="utf-8", newline="\n") as stream:
            print(*args, file=stream)

    deps, provenance = upstream.paths(FORMAL, pkg, exe("lean"))
    validate_build(build, exe("lean"), provenance, sha)
    article = (FORMAL / "Article.lean").read_bytes()
    statement = (FORMAL / "ArticleStatement.lean").read_bytes()
    refs = {"ArticleStatement": statement}
    for line in statement.decode("utf-8").splitlines():
        if re.search(r"\bimport\b", line):
            require(re.fullmatch(r"(?:public )?import Mathlib\.[\w.]+", line.strip()),
                    "Unexpected statement import " + line)

    reference = out / "reference" / "statement.ndjson"
    proof = out / "proof.ndjson"
    receipt = out / "digests.json"
    if not args.reuse:
        out.mkdir(exist_ok=False, parents=True)
        prepare(reference.parent, refs, deps, exe, reference, [STATEMENT])
        prepare(out / "full", {**refs, "Article": article}, [build / "lib", *deps], exe,
                proof, [STATEMENT, THEOREM])
    for mod, src in refs.items():
        require((reference.parent / source(mod)).read_bytes() == src,
                "Changed reference module " + mod)
    require((out / "full" / "Article.lean").read_bytes() == article, "Changed article source")
    require((out / "full" / "ArticleStatement.lean").read_bytes() == statement,
            "Changed statement source")
    audit = (out / "full" / "compile.log").read_text("utf-8")
    reports = re.findall(r"'(\S+)' depends on axioms:\s*\[([^\]]+)\]", audit)
    require(len(reports) == 1 and reports[0][0] == THEOREM and
            {a.strip() for a in reports[0][1].split(",")} == AXIOMS, "Unexpected Lean axiom report")
    fingerprints = {
        "Source verification": sha(build / "verification.txt"),
        "Build specification": sha(build / "build.json"),
        "Build progress": sha(build / "progress.jsonl"),
        "Runner": sha(Path(__file__)), "Lean": sha(exe("lean")), "Exporter": sha(exe("leanexport")),
        "Article source": hashlib.sha256(article).hexdigest(),
        "Statement source": hashlib.sha256(statement).hexdigest(),
        "Article compilation log": sha(out / "full" / "compile.log"),
        "Statement export": sha(reference), "Export": sha(proof),
    }
    if args.reuse:
        require(fingerprints == json.loads(receipt.read_text("utf-8")),
                "Inputs or exports differ from the original run")
    count = inspect(reference, proof)
    if not args.reuse:
        with receipt.open("x", encoding="utf-8") as f:
            json.dump(fingerprints, f, indent=2, sort_keys=True)
    log(provenance)
    log("Targets", THEOREM)
    for label, digest in fingerprints.items():
        log(label, "SHA-256", digest)
    log("Export bytes", proof.stat().st_size)
    log("Matched the independent statement and its dependencies byte for byte.",
        reference.stat().st_size, "bytes")
    log("Matching theorem type", THEOREM, "has type", STATEMENT)
    log("Safe declarations", count)
    log("Axioms", *sorted(AXIOMS))

    env = dict(os.environ, LEAN_ABORT_ON_PANIC="1", LEAN_PATH=str(out))
    for name in checks:
        log("Running", name, "SHA-256", sha(exe(name)))
        start = time.monotonic()
        with (out / (name + ".log")).open("ab") as w:
            result = subprocess.run([exe(name), *CHECKERS[name], proof], cwd=out,
                                    env=env, stdout=w, stderr=subprocess.STDOUT)
        log(name, "exit", result.returncode, "elapsed seconds", round(time.monotonic() - start, 1))
        result.check_returncode()
    require(sha(proof) == fingerprints["Export"] and sha(reference) == fingerprints["Statement export"],
            "Export changed during inspection or proof checking")
    if checks:
        log("All requested checks passed on the same export.")
    else:
        log("Statement and declaration checks passed. No external proof checker ran.")


if __name__ == "__main__":
    main()
