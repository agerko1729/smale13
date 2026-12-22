"""Copy unmodified agerko1729/hilbert-16-sextic modules, offline.
Not required if the supplied Sextic sources are already present.
Usage: python vendor.py PATH_TO_SEXTIC_CHECKOUT
"""
import re
import subprocess
import sys
from pathlib import Path

root = Path(__file__).resolve().parent
src = Path(sys.argv[1]).resolve()
pin = "18650d019705695280f5e73edd4829f3880f2acf"
if subprocess.check_output(["git","-C",src,"rev-parse","HEAD"],text=True).strip() != pin:
    raise ValueError("Wrong sextic release")
subprocess.run(["git","-C",src,"diff","--quiet","HEAD","--","Sextic","LICENSE",
                "lean-toolchain","lake-manifest.json"],check=True)

def put(p, data):
    dst = root/p
    if dst.exists() and dst.read_bytes() != data:
        raise ValueError("Refusing to overwrite " + str(dst))
    if not dst.exists():
        dst.parent.mkdir(exist_ok=True, parents=True)
        dst.write_bytes(data)

todo = ["Thirteen"]
seen = set()
while todo:
    item = todo.pop()
    if item in seen:
        continue
    seen.add(item)
    p = Path(item.replace(".", "/") + ".lean")
    if item.startswith("Sextic"):
        put(p,(src/p).read_bytes())
    deps = re.findall(r"^(?:(?:public|meta) )?import (?:all )?((?:Sextic|Thirteen)(?:\.\w+)*)\s*$",
                      (root/p).read_text("utf-8"), re.M)
    todo.extend(deps)
put("LICENSE-Sextic", (src/"LICENSE").read_bytes())
put("lean-toolchain", (src/"lean-toolchain").read_bytes())
put("lake-manifest.json", (src/"lake-manifest.json").read_bytes().replace(
    b'"name": "sextic"', b'"name": "thirteen"'))
print("Modules in root closure",len(seen))
print("Vendored sextic modules",sum(s.startswith("Sextic") for s in seen))
