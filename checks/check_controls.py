"""Exercise the export comparison and proof checkers on tiny controls.

Usage: python check_controls.py LEAN_BIN_DIRECTORY NEW_OUTPUT_DIRECTORY
These fixtures are restricted to the Control namespace. They never enter
the mathematical project or the full proof export.
"""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
sys.path.insert(0, str(root.parent/"formal"))
import compare

binary, out = (Path(s).resolve() for s in sys.argv[1:3])
out.mkdir(parents=True, exist_ok=False)
env = dict(os.environ, LEAN_ABORT_ON_PANIC="1", LEAN_PATH=str(out))
def exe(s):
    return binary/(s+(".exe" if os.name=="nt" else ""))
def run(name, *args, check=True, bad=False):
    settings = env.copy()
    if bad and name=="lean4lean":
        # Let this version fall back to its raw printer for the type mismatch.
        settings.pop("LEAN_ABORT_ON_PANIC")
    return subprocess.run([exe(name), *args], check=check,
                          cwd=out, env=settings, stdout=subprocess.PIPE, stderr=subprocess.PIPE)

# Isolate the tests from mathematical claims and all project dependencies.
compare.theorems = {"Control.a": "Control.A", "Control.b": "Control.B"}
(out/"Control.lean").write_text("""namespace Control
def A : Prop := True
def B : Prop := False → False
theorem a : A := True.intro
theorem b : B := fun h => h
end Control
""", encoding="utf-8")
run("lean","--trust=0","-o","Control.olean","Control.lean")
def export(names):
    return run("leanexport","Control","--",*names).stdout
ref = out/"reference.ndjson"
good = out/"good.ndjson"
wrong = out/"wrong.ndjson"
ref.write_bytes(export(compare.theorems.values()))
good.write_bytes(export([*compare.theorems.values(), *compare.theorems]))
compare.match(ref,good)
lines = good.read_bytes().splitlines(keepends=True)
idx = [i for i,line in enumerate(lines) if line.startswith(b'{"thm":')]
if len(idx)<2:
    raise ValueError("Missing fixture theorems")
a,b = [json.loads(lines[i])["thm"] for i in idx[-2:]]
def edit(k):
    # Only one field in theorem b changes.
    temp = lines.copy()
    temp[idx[-1]] = json.dumps({"thm":dict(b, **{k:a[k]})}, separators=(",",":")).encode()+b"\n"
    wrong.write_bytes(b"".join(temp))
def must_reject(expect):
    try:
        compare.match(ref,wrong)
    except ValueError as e:
        if expect not in str(e):
            raise
    else:
        raise ValueError("Statement comparison accepted an invalid control")
print("Comparison script SHA-256", hashlib.sha256(Path(compare.__file__).read_bytes()).hexdigest())
wrong.write_bytes(b" "+good.read_bytes())
must_reject("statement prefix")
edit("type")
must_reject("Unexpected type")
print("Changed statement prefix and changed theorem type rejected.")

edit("value")
compare.match(ref,wrong)
print("After changing only the proof, the statements still match.")
commands = {
    "leanchecker":["--from-export"],
    "lean4lean":["--import"],
    "leanchecker-paranoid":["--from-export"],
    "con-ron":[]
}
for name, args in commands.items():
    p = run(name,*args,good,check=False)
    q = run(name,*args,wrong,check=False,bad=True)
    for label, result in [("good",p),("wrong",q)]:
        (out/(name+"-"+label+".log")).write_bytes(result.stdout+result.stderr)
    print(name, "SHA-256", hashlib.sha256(exe(name).read_bytes()).hexdigest(),
          "valid exit", p.returncode, "invalid exit", q.returncode, flush=True)
    if p.returncode!=0 or q.returncode==0 or b"type mismatch" not in q.stdout+q.stderr:
        raise ValueError("Unexpected control results for "+name)
    if b"PANIC" in q.stderr+q.stdout:
        print(name, "also reported an error when printing the diagnostic.")
print("All four accepted the valid proof and rejected the ill-typed proof.")
