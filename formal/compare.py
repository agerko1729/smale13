"""Bind the statement in the proof export to the Mathlib-only Target.lean.

prepare() compiles only Target.lean in an empty project directory. match()
requires that the full export starts with the entire independent statement
export, including the transitive math library dependencies and their proofs.
It also checks the types of both main theorems.
The caller must run a proof checker on the full export as well.
"""
from pathlib import Path
import hashlib
import json
import os
import subprocess

theorems = {"Smale13.outgrows_powers": "Smale13.Result",
            "Smale13.estimates": "Smale13.Quantitative"}

def prepare(exe, source, deps, root):
    source = source.resolve()
    root.mkdir(exist_ok=False)
    path = Path("Thirteen")/"Target.lean"
    (root/path.parent).mkdir()
    (root/path).write_bytes(source.read_bytes())
    env = dict(os.environ, LEAN_ABORT_ON_PANIC="1",
               LEAN_PATH=os.pathsep.join(map(str, [root, *deps])))
    subprocess.run([exe("lean"), "-j2", "--trust=0", "-DautoImplicit=false",
                    "-DwarningAsError=true", "-o", path.with_suffix(".olean"), path],
                   env=env, cwd=root, check=True)
    independent = root/"statement.ndjson"
    with independent.open("xb") as w:
        subprocess.run([exe("leanexport"), "Thirteen.Target", "--", *theorems.values()],
                       env=env, cwd=root, stdout=w, check=True)
    return independent

def match(statement, proof):
    """Check the statement prefix and the exact type of each main theorem."""
    fingerprint = hashlib.sha256()
    labels = {0: ()}
    ids, expressions = {}, {}
    expected = {tuple(k.split(".")): tuple(v.split(".")) for k, v in theorems.items()}
    wanted = set(expected.values())
    matched = set()
    def add_name(obj):
        item = obj.get("str") or obj["num"]
        segment = item["str"] if "str" in item else item["i"]
        key = obj["in"]
        if key in labels:
            raise ValueError("Redefined name index")
        labels[key] = labels[item["pre"]] + (segment,)
    with statement.open("rb") as a, proof.open("rb") as b:
        for line in a:
            if line != b.readline():
                raise ValueError("The full export has a different statement prefix")
            fingerprint.update(line)
            if line.startswith(b'{"in":'):
                add_name(json.loads(line))
            elif line.startswith(b'{"def":'):
                entry = json.loads(line)["def"]
                label = labels[entry["name"]]
                if label in wanted:
                    if entry["levelParams"] or entry["safety"] != "safe" or label in ids.values():
                        raise ValueError("Unexpected statement definition")
                    ids[entry["name"]] = label
        if set(ids.values()) != wanted:
            raise ValueError("Missing statement definition")
        for line in b:
            if line.startswith(b'{"in":'):
                add_name(json.loads(line))
            elif line.startswith(b'{"const":'):
                obj = json.loads(line)
                idx = obj["const"]["name"]
                if idx in ids and obj["const"]["us"] == []:
                    expressions[obj["ie"]] = ids[idx]
            elif line.startswith(b'{"thm":'):
                obj = json.loads(line)["thm"]
                label = labels[obj["name"]]
                if label in expected:
                    if (obj["levelParams"] or expressions.get(obj["type"]) != expected[label]
                            or label in matched):
                        raise ValueError("Unexpected type or a repeated target theorem")
                    matched.add(label)
    if matched != set(expected):
        raise ValueError("Missing target theorem")
    return statement.stat().st_size, fingerprint.hexdigest()

if __name__ == "__main__":
    import sys
    size, digest = match(*map(Path, sys.argv[1:]))
    print("Matched the statement and all its dependencies.", size, "bytes, SHA-256", digest)
