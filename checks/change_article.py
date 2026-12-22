"""Negative control for Theorem 1.1 in an actual Lean proof export.

Usage: python change_article.py LEAN_BIN_DIRECTORY EXPORT_DIRECTORY NEW_WORK_DIR
EXPORT_DIRECTORY contains proof.ndjson, report.txt and reference/statement.ndjson.

Make one copy and change a single integer in it.
Use the proof's target proposition itself as its supposed proof. Its type
is Prop, which the kernel must distinguish from the target proposition.
Never alter an original file. Only diagnostic logs are retained.
"""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys
import time

target = 'Smale13.Article.main'

binary,source,out=(Path(p).resolve() for p in sys.argv[1:4])
proof=source/"proof.ndjson"
statement=source/"reference/statement.ndjson"
report=(source/"report.txt").read_text("utf-8")
out.mkdir(parents=True,exist_ok=False)
checkers={"leanchecker":["--from-export"], "lean4lean":["--import"],
          "leanchecker-paranoid":["--from-export"], "con-ron":[]}

def sha(f):
    h=hashlib.sha256()
    with f.open("rb") as reader:
        for b in iter(lambda:reader.read(1<<20),b""):
            h.update(b)
    return h.hexdigest()

def log(*a):
    with (out/"summary.txt").open("a",encoding="utf-8",newline="\n") as f:
        print(*a,file=f)
    print(*a,flush=True)

fingerprint, prefix = sha(proof), sha(statement)
if ("Export SHA-256 "+fingerprint not in report
        or "Statement export SHA-256 "+prefix not in report
        or "All requested checks passed on the same export." not in report):
    raise ValueError("Source differs from the successful export")
log("Input proof SHA-256",fingerprint)
log("Statement export SHA-256",prefix)
for name in checkers:
    if name+" exit 0 " not in report:
        raise ValueError(name+" did not check the unmodified input")

def copy_wrong(target,path):
    labels={0:()}
    label=tuple(target.split("."))
    changes=0
    with proof.open("rb") as f, path.open("xb") as w:
        for row in f:
            if row.startswith(b'{"in":'):
                obj=json.loads(row)
                part=obj.get("str") or obj["num"]
                token=part["str"] if "str" in part else part["i"]
                labels[obj["in"]]=labels[part["pre"]] + (token,)
            elif row.startswith(b'{"thm":'):
                obj=json.loads(row)["thm"]
                if labels[obj["name"]]==label:
                    old = obj["value"]
                    new = obj["type"]
                    pattern=rb'("value"\s*:\s*)'+str(old).encode()+rb'\b'
                    row,count=re.subn(pattern,lambda m:m[1]+str(new).encode(),row)
                    if count!=1 or old==new or json.loads(row)["thm"]!=dict(obj,value=new):
                        raise ValueError("Failed isolated proof change")
                    changes+=1
            w.write(row)
    if changes!=1:
        raise ValueError("Expected just one proof change")

def control():
    path=out/(target+".invalid.ndjson")
    copy_wrong(target,path)
    # copy_wrong changed only the theorem value. Also test the prefix directly.
    with statement.open("rb") as r, path.open("rb") as w:
        for block in iter(lambda:r.read(1 << 20),b""):
            if block!=w.read(len(block)):
                raise ValueError("Changed independent statement")
    log("Statement and theorem type match after replacing only the body of",target)
    log("SHA-256 of deliberately invalid input",sha(path))
    for name,args in checkers.items():
        exe=binary/(name+(".exe" if os.name=="nt" else ""))
        if "Running "+name+" SHA-256 "+sha(exe) not in report:
            raise ValueError("Executable differs from original check")
        env=dict(os.environ,LEAN_ABORT_ON_PANIC="1",LEAN_PATH=str(out))
        if name=="lean4lean":
            # Allow the raw diagnostic printer to report the type mismatch.
            env.pop("LEAN_ABORT_ON_PANIC")
        log("Running",name)
        dst=out/(target+"."+name+".log")
        t=time.monotonic()
        with dst.open("xb") as f:
            ret=subprocess.run([exe,*args,path],cwd=out,env=env,
                               stdout=f,stderr=subprocess.STDOUT)
        msg=dst.read_bytes()
        if not ret.returncode or target.encode() not in msg or b"type mismatch" not in msg:
            raise ValueError("Expected rejection at "+target+" by "+name+"; inspect "+str(dst))
        log(name,"exit",ret.returncode,"type mismatch at",target,
            "elapsed seconds",round(time.monotonic()-t,1))
    path.unlink()
control()
if sha(proof)!=fingerprint or sha(statement)!=prefix:
    raise ValueError("Original changed during controls")
log("All four programs rejected the deliberate proof error at Smale13.Article.main.")
