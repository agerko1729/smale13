"""Check the distributed proof export in an empty directory.
Requires Python 3.10+ and a Lean 4.35.0 binary directory. No project
build, internet connection, or external Lean packages are required.

Usage: python check_export.py LEAN_BIN PROOF_GZ NEW_WORK_DIR [CHECKERS]
The digests are taken from the adjacent report.txt. To check against
a newly compiled mathematical statement, also run bind.py.
"""
from pathlib import Path
import gzip
import hashlib
import os
import json
import re
import subprocess
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent/"formal"))
import compare

binary, original, out = (Path(x).resolve() for x in sys.argv[1:4])
report = (here/"report.txt").read_text("utf-8")
def entry(key):
    found = re.findall("^"+re.escape(key)+r" (.+)$",report,re.MULTILINE)
    if not found or len(set(found)) != 1:
        raise ValueError("Missing or ambiguous "+key)
    return found[0]
expected = entry("Export SHA-256")
size = int(entry("Export bytes"))
prefix_hash = entry("Statement export SHA-256")
prefix_size = int(entry("Matched both independent statements and their dependencies byte for byte.").split()[0])
if not 0<prefix_size<size:
    raise ValueError("Invalid sizes")
src = here.parent/"formal/Thirteen/Target.lean"
if hashlib.sha256(src.read_bytes()).hexdigest()!=entry("Statement source SHA-256"):
    raise ValueError("Changed Target.lean")
if hashlib.sha256(Path(compare.__file__).read_bytes()).hexdigest()!=entry("Comparison script SHA-256"):
    raise ValueError("Changed comparison script")

out.mkdir(parents=True,exist_ok=False)
proof, prefix = out/"proof.ndjson", out/"prefix.ndjson"
total, h = 0, hashlib.sha256()
with gzip.open(original,"rb") as reader, proof.open("xb") as w, prefix.open("xb") as v:
    for block in iter(lambda:reader.read(1<<20),b""):
        if total+len(block)>size:
            raise ValueError("Decompressed file is too large")
        if total<prefix_size:
            v.write(block[:prefix_size-total])
        w.write(block)
        total += len(block)
        h.update(block)
if total!=size or h.hexdigest()!=expected:
    raise ValueError("Wrong proof export")
print("Matched proof SHA-256",expected,flush=True)
if compare.match(prefix,proof)!=(prefix_size,prefix_hash):
    raise ValueError("Wrong statement prefix")
print("Matched the reported statement digest and both theorem types.",flush=True)

names = {0:()}
axioms = set()
remaining = {tuple(t.split(".")) for t in entry("Targets").split()}
with proof.open("rb") as f:
    for line in f:
        if line.startswith(b'{"in":'):
            obj = json.loads(line)
            part = obj.get("str") or obj["num"]
            names[obj["in"]] = names[part["pre"]] + ((part["str"] if "str" in part else part["i"]),)
        elif line.startswith(b'{"thm":'):
            remaining.discard(names[json.loads(line)["thm"]["name"]])
        elif line.startswith(b'{"axiom":'):
            axioms.add(names[json.loads(line)["axiom"]["name"]])
if remaining or axioms!={("propext",), ("Classical","choice"), ("Quot","sound")}:
    raise ValueError("Missing theorem or unexpected axiom")
print("Checked theorem names and the three permitted axioms.",flush=True)

commands = {"leanchecker":["--from-export"], "lean4lean":["--import"],
            "leanchecker-paranoid":["--from-export"], "con-ron":[]}
env = dict(os.environ, LEAN_ABORT_ON_PANIC="1", LEAN_PATH=str(out))
for name in (sys.argv[4:] or list(commands)):
    args = commands[name]
    program = binary/(name+(".exe" if os.name=="nt" else ""))
    print("Checking with",name,"SHA-256",hashlib.sha256(program.read_bytes()).hexdigest(),flush=True)
    with (out/(name+".log")).open("xb") as log:
        subprocess.run([program,*args,proof],cwd=out,env=env,check=True,
                       stdout=log,stderr=subprocess.STDOUT)
    print(name,"accepted",flush=True)
