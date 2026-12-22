"""Compare the actual Lean library inputs to the Git trees at the recorded commits.

Usage: python check_sources.py UPSTREAM_JSON LAKE_PACKAGES SEXTIC_CHECKOUT
Inputs are read-only. Git blob IDs and SHA-256 hashes check distinct things.
"""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

raw, packages, sextic = [Path(x).resolve() for x in sys.argv[1:4]]
project = Path(__file__).resolve().parent.parent
def digest(data):
    return hashlib.sha256(data).hexdigest()
def tree(folder,rev):
    cmd=["git","--no-replace-objects","-C",str(folder),"ls-tree","-r","-z",rev]
    names={}
    for item in subprocess.check_output(cmd).split(b"\0"):
        if not item: continue
        attr,path=item.split(b"\t",1)
        mode,kind,oid=attr.split(b" ")
        if kind==b"blob" and mode in {b"100644",b"100755"}:
            names[path.decode()]=oid.decode()
    return names
def gitid(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
def count_check(folder,rev,files,mapping):
    idx=tree(folder,rev)
    direct=nl=0
    for rel,checksum in sorted(files.items()):
        data=mapping(rel).read_bytes()
        if digest(data)!=checksum:
            raise ValueError("Changed source "+rel)
        if gitid(data)==idx[rel]:
            direct+=1
        elif gitid(data.replace(b"\r\n",b"\n"))==idx[rel]:
            nl+=1
        else:
            raise ValueError(f"Different Git blob for {rel} at {rev}")
    print(rev, "blob matches", direct,"CRLF-normalized matches",nl)
records=json.loads(raw.read_text("utf-8"))
assert records["count"]==len(records["modules"])
spec=records["environment"]
pins=json.loads((project/"formal/lake-manifest.json").read_text("utf-8"))
if spec["packages"]!={item["name"]:item["rev"] for item in pins["packages"]}:
    raise ValueError("Unexpected package revisions")
print("Build report SHA-256",digest(raw.read_bytes()))
inputs={p:{} for p in spec["packages"]}
for name, (checksum,_,_) in records["modules"].items():
    rel=name.replace(".","/")+".lean"
    owning=[p for p in inputs if (packages/p/rel).is_file()]
    if len(owning)!=1:
        raise ValueError("Missing or ambiguous source "+rel)
    inputs[owning[0]][rel]=checksum
for p,files in inputs.items():
    print(p,end=" ")
    count_check(packages/p,spec["packages"][p],files,lambda rel:packages/p/rel)
pin=next(item["SHA"] for item in json.loads((project/"sources/manifest.json").read_text("utf-8"))
         if item["Name"]=="hilbert-16-sextic")
extra={f.relative_to(project/"formal").as_posix():digest(f.read_bytes())
       for f in (project/"formal/Sextic").rglob("*.lean")}
print("Sextic",end=" ")
count_check(sextic,pin,extra,lambda rel:project/"formal"/rel)
print("Verified",records["count"],"upstream and",len(extra),"vendored Lean source files.")
