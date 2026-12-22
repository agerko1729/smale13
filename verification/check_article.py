"""Check Theorem 1.1 directly from the distributed Lean export.

Usage: python check_article.py LEAN_BIN NEW_DIRECTORY [CHECKER ...] [--packages P]

The default is leanchecker. No project build is needed. Without --packages
the statement is compared to its recorded digest. With --packages P it
is also compiled independently from the Mathlib-only source and compared
byte for byte. In the latter case, P is a directory of prepared Lake
packages. THIRTEEN_UPSTREAM may point to a strict rebuilt dependency tree.
"""
import argparse
import hashlib
import lzma
import os
from pathlib import Path
import re
import subprocess
import sys
import time

from article import CHECKERS, FORMAL, STATEMENT, THEOREM, inspect, prepare, require


def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bin", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("checkers", nargs="*")
    parser.add_argument("--packages", type=Path)
    args = parser.parse_intermixed_args()
    binary, out = args.bin.resolve(), args.out.resolve()
    checks = args.checkers or ["leanchecker"]
    if set(checks) - CHECKERS.keys() or len(set(checks)) != len(checks):
        parser.error("Select distinct checkers from " + ", ".join(CHECKERS))

    def exe(name):
        return binary / (name + (".exe" if os.name == "nt" else ""))

    src = FORMAL / "ArticleStatement.lean"
    archive = FORMAL.parent / "proof" / "Article.ndjson.xz"
    report = (FORMAL.parent / "verification" / "article" / "report.txt").read_text("utf-8")

    def field(key, pattern="[0-9a-f]{64}"):
        hits = re.findall("^" + re.escape(key) + " (" + pattern + ")$", report, re.M)
        require(len(hits) == 1, "Expected one report field for " + key)
        return hits[0]

    size = int(field("Export bytes", r"\d+"))
    prefix_size = int(field("Matched the independent statement and its dependencies byte for byte.",
                            r"\d+ bytes").split()[0])
    require(0 < prefix_size < size, "Unexpected lengths")
    require(sha(src) == field("Statement source SHA-256"), "Changed statement source")
    require(sha(FORMAL / "Article.lean") == field("Article source SHA-256"),
            "Changed proof source")
    for name in checks:
        require(exe(name).is_file(), "Missing checker " + name)
    out.mkdir(parents=True, exist_ok=False)
    proof, reference = out / "proof.ndjson", out / "reference" / "statement.ndjson"
    count = 0
    with lzma.open(archive, "rb") as r, proof.open("xb") as w:
        while block := r.read(1 << 20):
            count += len(block)
            require(count <= size, "Oversized export")
            w.write(block)
    digest = field("Export SHA-256")
    require(count == size and sha(proof) == digest, "Proof export digest or size mismatch")
    print("Proof SHA-256", digest, flush=True)
    if args.packages:
        sys.path.insert(0, str(FORMAL))
        import upstream
        deps, provenance = upstream.paths(FORMAL, args.packages.resolve(), exe("lean"))
        for line in src.read_text("utf-8").splitlines():
            if re.search(r"\bimport\b", line):
                require(re.fullmatch(r"(?:public )?import Mathlib\.[\w.]+", line.strip()),
                        "Unexpected statement import " + line)
        print("Independently compiling the statement.", provenance, flush=True)
        prepare(reference.parent, {"ArticleStatement": src.read_bytes()},
                deps, exe, reference, [STATEMENT])
    else:
        print("Checking the statement prefix against the supplied digest. "
              "No independent statement compilation requested.", flush=True)
        reference.parent.mkdir()
        with proof.open("rb") as r, reference.open("xb") as w:
            remaining = prefix_size
            while remaining:
                block = r.read(min(remaining, 1 << 20))
                require(block, "Truncated export")
                w.write(block)
                remaining -= len(block)
    require(reference.stat().st_size == prefix_size and
            sha(reference) == field("Statement export SHA-256"), "Statement digest mismatch")
    declarations = inspect(reference, proof)
    require(declarations == int(field("Safe declarations", r"\d+")), "Declaration count mismatch")
    print("Matched", prefix_size, "bytes and the exact theorem type", THEOREM, ":", STATEMENT)
    print("Safe declarations", declarations, flush=True)
    env = dict(os.environ, LEAN_PATH=str(out), LEAN_ABORT_ON_PANIC="1")
    for name in checks:
        start = time.monotonic()
        print("Running", name, "SHA-256", sha(exe(name)), flush=True)
        with (out / (name + ".log")).open("xb") as w:
            subprocess.run([exe(name), *CHECKERS[name], proof], cwd=out, env=env,
                           stdout=w, stderr=subprocess.STDOUT, check=True)
        print(name, "accepted in", round(time.monotonic() - start, 1), "seconds", flush=True)
    require(sha(proof) == digest, "Proof changed during checks")
    print("All requested article checks passed.")


if __name__ == "__main__":
    main()
