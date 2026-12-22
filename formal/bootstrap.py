"""Rebuild every non-toolchain dependency of Thirteen.lean from its sources.
Usage: python bootstrap.py LEAN PACKAGES NEW_DIRECTORY [JOBS] [--resume]

ProofWidgets' standard JS bundle must be present in the checkout. Dependency
discovery uses Lean's module-header parser. Only the new library and the
distributed Lean toolchain are on the Lean search path during compilation.
Resume validates the digests of prior inputs and outputs.
"""
import concurrent.futures as tasks
import hashlib
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import subprocess
import sys
import time

root = Path(__file__).resolve().parent
sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)
lean, pkg, out = (Path(a).resolve() for a in sys.argv[1:4])
resume = "--resume" in sys.argv[4:]
jobs = int(next((a for a in sys.argv[4:] if a != "--resume"), "2"))

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

version = subprocess.check_output([lean,"--version"],text=True).strip()
if "version 4.35.0," not in version:
    raise ValueError(version)
out.mkdir(parents=True,exist_ok=resume)
lib = out/"lib"
lib.mkdir(exist_ok=resume)
env = dict(os.environ,LEAN_PATH=str(lib),LEAN_ABORT_ON_PANIC="1")
manifest = json.loads((root/"lake-manifest.json").read_text("utf-8"))
roots = [root]
tracked = {}
for p in manifest["packages"]:
    checkout = pkg/p["name"]
    roots.append(checkout)
    git = ["git","-C",str(checkout)]
    rev = subprocess.check_output(git+["rev-parse","HEAD"],text=True).strip()
    if rev != p["rev"]:
        raise RuntimeError(f"Wrong release for {checkout}: {rev}")
    subprocess.run(git+["diff","--quiet","HEAD","--"],check=True)
    paths = subprocess.check_output(git+["ls-files","-z","--","*.lean"])
    tracked[checkout] = set(paths.decode("utf-8").split("\0"))
widgets = sorted((pkg/"proofwidgets"/"widget"/"js").glob("*.js"))
if not widgets:
    raise RuntimeError("Missing ProofWidgets JS bundle")
manifest_file = out/"build.json"
spec = {"version":version,"lean":sha(lean),"manifest":sha(root/"lake-manifest.json"),
        "parser":sha(root/"Imports.lean"),"scripts":{f.name:sha(f) for f in widgets},
        "packages":{p["name"]:p["rev"] for p in manifest["packages"]}}
if manifest_file.is_file() and json.loads(manifest_file.read_text("utf-8"))!=spec:
    raise ValueError("Inconsistent environment")
manifest_file.write_text(json.dumps(spec,sort_keys=True,indent=2)+"\n",encoding="utf-8")

print(version)
raw = subprocess.check_output([lean,"--run","Imports.lean",*roots],cwd=root,env=env,
                               encoding="utf-8")
sources, graph = {}, {}
for line in raw.splitlines():
    name, (dir_, children) = json.loads(line)
    home = Path(dir_)
    if home == root:
        if name.split(".")[0] not in ("Sextic","Thirteen"):
            raise ValueError("Unexpected local module "+name)
        continue
    rel = name.replace(".","/")+".lean"
    if rel not in tracked[home]:
        raise ValueError("Untracked upstream source "+str(home/rel))
    sources[name] = (home,rel)
    graph[name] = children
graph = {n:sorted(set(ds).intersection(sources)) for n,ds in graph.items()}
digests = {n:sha(h/r) for n,(h,r) in sources.items()}
history = out/"progress.jsonl"
done = {}
flags = ["-j2","--trust=0"]
def opts(n):
    if n.startswith("Mathlib"):
        return flags+["-DautoImplicit=false","-DmaxSynthPendingDepth=3",
                      "-Dweak.linter.unreachableTactic=false","-Dweak.linter.unnecessarySeqFocus=false"]
    return flags
def record(n):
    dst = lib/n.replace(".","/")
    files = [Path(str(dst)+ext) for ext in
             (".olean",".olean.private",".olean.server",".ir",".ir.sig")]
    if not files[0].is_file():
        raise ValueError(f"Missing {files[0]}")
    return [digests[n],opts(n),{f.name:sha(f) for f in files if f.is_file()}]
if history.exists():
    for line in history.read_text("utf-8").splitlines():
        n,entry = json.loads(line)
        if n in digests:
            if entry!=record(n):
                raise ValueError("Changed source, flags or output of "+n)
            done[n] = entry
print(f"Upstream modules: {len(sources)}. Validated previous builds: {len(done)}.")
def compile_one(n):
    home, rel = sources[n]
    target = (lib/rel).with_suffix(".olean")
    target.parent.mkdir(exist_ok=True,parents=True)
    p = subprocess.run([lean,*opts(n),"-o",target,rel],cwd=home,env=env,
                       stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                       encoding="utf-8",errors="replace")
    if p.stdout.strip():
        print(n,p.stdout.strip())
    if p.returncode:
        raise RuntimeError(f"Compilation failed in {n}, exit {p.returncode}")
    return record(n)

ts = time.monotonic()
order = TopologicalSorter(graph)
order.prepare()
active = {}
ready = []
with tasks.ThreadPoolExecutor(jobs) as pool, history.open("a",encoding="utf-8") as log:
    while order.is_active():
        todo = order.get_ready()
        while todo:
            for n in todo:
                if n in done:
                    order.done(n)
                else:
                    ready.append(n)
            todo = order.get_ready()
        while ready and len(active)<jobs:
            n = ready.pop()
            active[pool.submit(compile_one,n)] = n
        if not active:
            break
        completed,_ = tasks.wait(active,return_when=tasks.FIRST_COMPLETED)
        for f in completed:
            n = active.pop(f)
            done[n] = f.result()
            print(json.dumps([n,done[n]]),file=log,flush=True)
            order.done(n)
            print(f"{len(done)}/{len(graph)} {n} {time.monotonic()-ts:.0f}s")

if done.keys()!=sources.keys():
    raise RuntimeError("Incomplete closure")
for n,(h,r) in sources.items():
    if sha(h/r)!=digests[n] or record(n)!=done[n]:
        raise RuntimeError("Changed source or outputs of "+n)
summary = {"environment":spec,"runnerSha256":sha(Path(__file__)),"count":len(done),
           "modules":done}
(out/"upstream.json").write_text(json.dumps(summary,sort_keys=True,indent=1)+"\n",
                                 encoding="utf-8",newline="\n")
print("Upstream source build complete. SHA-256 of report",sha(out/"upstream.json"))
