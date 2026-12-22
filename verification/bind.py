"""Compile only the stand-alone statement and compare it to a proof export.
Usage: python bind.py LEAN_BIN LAKE_PACKAGES PROOF_NDJSON NEW_WORK_DIR

Set THIRTEEN_UPSTREAM for use with fresh dependencies from bootstrap.py.
The target alone and the pinned mathematical libraries must be trusted.
A proof checker must check the proof export too.
"""
import os
from pathlib import Path
import sys

formal = Path(__file__).resolve().parents[1]/"formal"
sys.path.insert(0, str(formal))
import compare
import upstream

binary,pkg,proof,work = (Path(x).resolve() for x in sys.argv[1:5])
def exe(name):
    return binary/(name+(".exe" if os.name=="nt" else ""))
deps, about = upstream.paths(formal,pkg,exe("lean"))
print(about,flush=True)
statement = compare.prepare(exe,formal/"Thirteen/Target.lean",deps,work)
n,digest = compare.match(statement,proof)
print("Verified",n,"statement bytes including dependent declarations.")
print("Statement SHA-256",digest)
for thm,target in compare.theorems.items():
    print(thm,"has type",target)
