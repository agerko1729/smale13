"""Export the target proofs and all their transitive dependencies for fresh checks.
Run after recheck.py. Arguments are LEAN_BIN_DIRECTORY LAKE_PACKAGES BUILD
NEW_OUTPUT_DIRECTORY [CHECKER ...]. BUILD contains recheck.py's lib/ and
verification.txt. The immutable export is written just once. This checks the
actual proof bodies of the used external declarations too.
"""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time
import upstream
import compare

home = Path(__file__).resolve().parent
binary, pkg, build, out = [Path(s).resolve() for s in sys.argv[1:5]]
reuse = "--reuse" in sys.argv[5:]
out.mkdir(parents=True, exist_ok=reuse)
export = out/"proof.ndjson"
def sha(p):
    h = hashlib.sha256()
    with p.open("rb") as data:
        for part in iter(lambda:data.read(1024*1024),b""):
            h.update(part)
    return h.hexdigest()
def exe(x):
    return str(binary/(x+(".exe" if os.name=="nt" else "")))

# Exclude all other project build locations from the exporter's path.
deps, provenance = upstream.paths(home,pkg,Path(exe("lean")))
if provenance not in (build/"verification.txt").read_text("utf-8"):
    raise ValueError("The source build used different dependencies")
env = dict(os.environ, LEAN_ABORT_ON_PANIC="1")
env["LEAN_PATH"] = os.pathsep.join(str(q) for q in [build/"lib",*deps] if q.exists())
targets = [*compare.theorems, "Thirteen.Gaussian.explicit_gaussian",
           "Thirteen.Robust.grid_bound",
           "Thirteen.Robust.grid_growth",
           "Thirteen.Classic.grid_bound",
           "Thirteen.Classic.grid_growth",
           "Thirteen.Classic.OneEven.grid_bound",
           "Thirteen.Classic.OneEven.grid_growth",
           "Thirteen.Classic.OneEven.negative_answer", "Thirteen.Classic.OneEven.growth_rate",
           "Thirteen.Classic.OneEven.rate_explicit",
           "Thirteen.Smale.general", "Thirteen.Smale.lienard",
           "Thirteen.negative_answer", "Thirteen.Tau.integer_counterexamples",
           "Thirteen.Tau.real_counterexamples", "Thirteen.Robust.negative_answer",
           "Thirteen.Robust.explicit_bound", "Thirteen.Classic.negative_answer",
           "Thirteen.Classic.explicit_bound", "Thirteen.Classic.integer_negative_answer",
           "Thirteen.Classic.growth_rate", "Thirteen.Robust.growth_rate",
           "Thirteen.Classic.enhanced_explicit_bound", "Thirteen.Robust.enhanced_explicit_bound",
           "Thirteen.Classic.enhanced_growth_rate", "Thirteen.Robust.enhanced_growth_rate",
           "Thirteen.Tau.explicit_bound", "Thirteen.Tau.growth_rate",
           "Thirteen.Universal.planar_isolation", "Thirteen.Universal.lienard_isolation"]
def log(*args):
    msg = " ".join(map(str,args))
    print(msg,flush=True)
    with (out/"report.txt").open("a",encoding="utf-8",newline="\n") as stream:
        print(msg,file=stream)
log("Source verification SHA-256", sha(build/"verification.txt"))
log(provenance)
log("Runner SHA-256",sha(Path(__file__)))
log("Targets", *targets)
log("Exporter SHA-256",sha(Path(exe("leanexport"))))
log("Statement source SHA-256", sha(home/"Thirteen/Target.lean"))
log("Comparison script SHA-256", sha(Path(compare.__file__)))
if reuse:
    if ("Export SHA-256 "+sha(export)) not in (out/"report.txt").read_text(encoding="utf-8"):
        raise ValueError("Export does not match previous digest")
    statement = out/"reference/statement.ndjson"
    if ("Statement export SHA-256 "+sha(statement)) not in (out/"report.txt").read_text(encoding="utf-8"):
        raise ValueError("Reference does not match previous digest")
    if sha(out/"reference/Thirteen/Target.lean") != sha(home/"Thirteen/Target.lean"):
        raise ValueError("Reference statement source changed")
else:
    statement = compare.prepare(exe, home/"Thirteen/Target.lean", deps, out/"reference")
    with export.open("xb") as stream, (out/"export.log").open("wb") as err:
        subprocess.run([exe("leanexport"),"Thirteen","--",*compare.theorems.values(),*targets],env=env,cwd=home,
            stdout=stream,stderr=err,check=True)
log("Export bytes",export.stat().st_size)
hash0 = sha(export)
log("Export SHA-256",hash0)
size,digest = compare.match(statement, export)
log("Statement export SHA-256",digest)
log("Matched both independent statements and their dependencies byte for byte.", size, "bytes")
for key, value in compare.theorems.items():
    log("Matching theorem type", key, "has type", value)

def inspect():
    """Check that every requested theorem and only the permitted axioms occur."""
    # Keep namespace components separate so a literal dot cannot mimic a namespace.
    fields = {0:()}
    missing = {tuple(t.split(".")) for t in targets}
    allowed = {("propext",),("Classical","choice"),("Quot","sound")}
    ax = set()
    with export.open("rb") as lines:
        for line in lines:
            if not line.startswith((b'{"in":',b'{"axiom":',b'{"thm":')):
                continue
            obj=json.loads(line)
            if "in" in obj:
                item=obj.get("str") or obj["num"]
                label=item["str"] if "str" in item else item["i"]
                fields[obj["in"]]=fields[item["pre"]]+(label,)
            elif "thm" in obj:
                missing.discard(fields[obj["thm"]["name"]])
            elif "axiom" in obj:
                ax.add(fields[obj["axiom"]["name"]])
    if ax!=allowed or missing:
        raise ValueError(f"Missing theorems {missing} or unexpected axioms {ax}")
    log("Confirmed all named targets as theorems. Axioms", *sorted(".".join(t) for t in ax))
inspect()

cfg = out/"nanoda.json"
cfg.write_text(json.dumps({
    "use_stdin":False,"export_file_path":str(export),
    "permitted_axioms":["propext","Quot.sound","Classical.choice"],
    "unpermitted_axiom_hard_error":True,"num_threads":4,
    "nat_extension":True,"string_extension":True
}),encoding="utf-8")
commands = {
    "leanchecker":["--from-export",str(export)],
    "nanoda_bin":[str(cfg)],
    "lean4lean":["--import",str(export)],
    "leanchecker-paranoid":["--from-export",str(export)],
    "con-ron":[str(export)],
    "con-leche":[str(export)]
}
bad=[]
for name in [s for s in sys.argv[5:] if s != "--reuse"] or ["leanchecker","lean4lean","leanchecker-paranoid","con-ron"]:
    log("Running",name,"SHA-256",sha(Path(exe(name))))
    start=time.monotonic()
    with (out/(name+".log")).open("wb") as w:
        try:
            ret=subprocess.run([exe(name),*commands[name]],cwd=out,env=env,
                stdout=w,stderr=subprocess.STDOUT)
        except OSError as e:
            log(name, "could not launch", e)
            bad.append(name)
            continue
    log(name,"exit",ret.returncode,"elapsed seconds",round(time.monotonic()-start,1))
    if ret.returncode != 0:
        bad.append(name)
if hash0 != sha(export):
    raise ValueError("Export changed")
if bad:
    raise RuntimeError("Failed checks "+repr(bad))
log("All requested checks passed on the same export.")
