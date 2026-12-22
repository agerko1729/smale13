"""Clean offline source build, public statement audit and Lean kernel replay.
Adapted from A. Gerko's hilbert-16-sextic/recheck.py.
Usage: python recheck.py LEAN LAKE_PACKAGES OUTPUT_DIRECTORY [JOBS] [--resume]
Only external libraries are precompiled. The fresh project directory always
comes first on the search path. No prior project binaries are needed.
"""
import concurrent.futures as tasks
from graphlib import TopologicalSorter
from hashlib import sha256
from pathlib import Path
import json
import os
import re
import subprocess
import sys
import time
import upstream

root = Path(__file__).resolve().parent
sys.stdout.reconfigure(encoding="utf-8")
lean, pkg, out = (Path(a).resolve() for a in sys.argv[1:4])
version = subprocess.check_output([lean, "--version"], text=True).strip()
if "version 4.35.0," not in version:
    raise RuntimeError(version)
resume = "--resume" in sys.argv[4:]
jobs = int(next((s for s in sys.argv[4:] if s != "--resume"), "2"))
out.mkdir(parents=True, exist_ok=resume)
lib = out/"lib"
lib.mkdir(exist_ok=resume)
manifest = json.loads((root/"lake-manifest.json").read_text("utf-8"))
libs = [lib]
checkouts = []
for p in manifest["packages"]:
    checkout = pkg/p["name"]
    git = ["git", "-C", str(checkout)]
    rev = subprocess.check_output(git+["rev-parse","HEAD"],text=True).strip()
    if rev != p["rev"]:
        raise RuntimeError(f"Wrong release for {checkout}: {rev}")
    subprocess.run(git+["diff","--quiet","HEAD","--"],check=True)
    checkouts.append(f"{p['name']} {rev}")
deps, provenance = upstream.paths(root,pkg,lean)
libs.extend(deps)
env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(t) for t in libs))

def digest(f):
    return sha256((root/f).read_bytes()).hexdigest()

def src(name):
    return name.replace(".", "/") + ".lean"

# Only files in the import closure of Thirteen are part of this proof.
graph = {}
todo = ["Thirteen"]
while todo:
    name = todo.pop()
    if name in graph:
        continue
    raw = (root/src(name)).read_text("utf-8")
    ds = re.findall(r"^(?:(?:public|meta) )?import (?:all )?((?:Sextic|Thirteen)(?:\.\w+)*)\s*$",
                    raw, re.M)
    graph[name] = ds
    todo.extend(ds)
statements = {"Thirteen.Target", "Thirteen.Gaussian.Statement",
              "Thirteen.OneEven.Statement", "Thirteen.OneEven.IntegerStatement",
              "Thirteen.Statement", "Thirteen.Tau.Statement", "Thirteen.Robust.Statement",
              "Thirteen.Classic.Statement", "Thirteen.Questions", "Thirteen.Nest.Statement",
              "Thirteen.Nest.RationalStatement", "Thirteen.Integral.Statement"}
for name in statements:
    if set(graph[name]) - statements:
        raise ValueError(f"Public statement {name} imports project proof code")
if graph["Thirteen.Target"]:
    raise ValueError("The stand-alone statement imports a project module")

other = ["Audit.lean", "Replay.lean", "Imports.lean", "lake-manifest.json", "lakefile.toml",
         "lean-toolchain", "recheck.py", "vendor.py", "LICENSE-Sextic", "bootstrap.py",
         "upstream.py", "external.py", "compare.py"]
inputs = sorted(src(name) for name in graph)
snapshot = {f:digest(f) for f in inputs+other}

flags = ["-j2", "--trust=0", "-DautoImplicit=false", "-DwarningAsError=true"]
spec = {"inputs":snapshot, "lean":upstream.sha(lean), "version":version,
        "flags":flags, "upstream":provenance, "packages":checkouts}
build = out/"build.json"
if resume:
    if json.loads(build.read_text("utf-8")) != spec:
        raise ValueError("Source or environment changed since the first build")
else:
    build.write_text(json.dumps(spec,indent=1,sort_keys=True)+"\n",encoding="utf-8")

def artifacts(name):
    base = lib/name.replace(".","/")
    outs = [Path(str(base)+suffix) for suffix in
            (".olean",".olean.private",".olean.server",".ir",".ir.sig")]
    if not outs[0].exists():
        raise ValueError(f"Missing {outs[0]}")
    return {f.name:upstream.sha(f) for f in outs if f.is_file()}

history = out/"progress.jsonl"
completed = {}
if resume and history.is_file():
    for line in history.read_text("utf-8").splitlines():
        name, data = json.loads(line)
        if name not in graph or name in completed or data != artifacts(name):
            raise ValueError("Invalid prior output for "+name)
        if not all(dep in completed for dep in graph[name]):
            raise ValueError("Unverified dependency of "+name)
        completed[name] = data
    print(f"Validated {len(completed)} earlier modules.",flush=True)

def run(*args):
    cmd = [str(lean), *flags, *args]
    for attempt in range(4):
        proc = subprocess.run(cmd,env=env,cwd=root,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                              encoding="utf-8",errors="replace")
        if proc.returncode == 0:
            return proc.stdout
        print(proc.stdout,flush=True)
        transient = any(s in proc.stdout.lower() for s in
                        ["failed to read file", "out of memory", "bad_alloc"])
        if not transient or attempt == 3:
            raise RuntimeError(f"Lean returned {proc.returncode} for {args}")
        time.sleep(30*(attempt+1))

def compile_mod(name):
    dst = (lib/src(name)).with_suffix(".olean")
    dst.parent.mkdir(parents=True,exist_ok=True)
    output = run("-o",str(dst),src(name))
    if output.strip():
        print(output.strip(),flush=True)

print(version,flush=True)
order = TopologicalSorter(graph)
order.prepare()
active, ready = {}, []
with tasks.ThreadPoolExecutor(jobs) as pool, history.open("a",encoding="utf-8") as log:
    while order.is_active():
        todo = order.get_ready()
        while todo:
            for name in todo:
                if name in completed:
                    order.done(name)
                else:
                    ready.append(name)
            todo = order.get_ready()
        while ready and len(active)<jobs:
            name = ready.pop(0)
            active[pool.submit(compile_mod,name)] = name
        if not active:
            break
        done,_ = tasks.wait(active,return_when=tasks.FIRST_COMPLETED)
        for f in done:
            f.result()
            name = active.pop(f)
            completed[name] = artifacts(name)
            print(json.dumps([name,completed[name]]),file=log,flush=True)
            order.done(name)
            print(f"{len(completed)}/{len(graph)} {name}",flush=True)

if set(completed) != set(graph):
    raise RuntimeError("Incomplete project")
files = set()
for name, data in completed.items():
    if artifacts(name)!=data:
        raise ValueError("Changed outputs of "+name)
    files.update((lib/name.replace(".","/")).parent/filename for filename in data)
if files != set(f for f in lib.rglob("*") if f.is_file()):
    raise ValueError("Unexpected project outputs")
audit = run("Audit.lean")
checks = re.findall(r"'(\S+)' depends on axioms:\s*\[([^\]]+)\]",audit)
expected = set(re.findall(r"^#print axioms (\S+)",(root/"Audit.lean").read_text("utf-8"),re.M))
if {name for name,_ in checks} != expected or "Thirteen.negative_answer" not in expected:
    raise ValueError("Incomplete axiom report")
for name, axioms in checks:
    if set(re.findall(r"[\w.]+",axioms))-{"propext","Classical.choice","Quot.sound"}:
        raise ValueError(f"Unexpected axiom in {name}: {axioms}")
print("Axiom audit passed. Replaying declarations.",flush=True)
replay = run("--run","Replay.lean")
if f"in {len(graph)} project modules." not in replay:
    raise ValueError(replay)
print(replay,flush=True)
for path,h in snapshot.items():
    if digest(path) != h:
        raise RuntimeError("Changed during build: "+path)
(out/"verification.txt").write_text("\n".join([version,"",
    "All project modules compiled from source with --trust=0, -DautoImplicit=false,",
    "and -DwarningAsError=true. This replay trusts the external libraries.",
    provenance, "", "External package commits", *checkouts, "", "Replay", replay,
    "Statement and axiom audit",audit,"SHA-256 source digests",
    *(f"{h}  {path}" for path,h in snapshot.items()),""]),encoding="utf-8",newline="\n")
