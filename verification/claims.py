"""Independently compile ten theorem types from statement-only sources.

Usage: python claims.py LEAN_BIN LAKE_PACKAGES PROOF_NDJSON NEW_WORK_DIR
Optionally set THIRTEEN_UPSTREAM to the output of bootstrap.py.
"""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import sys

here = Path(__file__).resolve().parent
formal = here.parent/"formal"
sys.path.insert(0,str(formal))
import upstream

# Ordered statement modules. No project proof module is copied or loaded.
inputs = [
    "Thirteen.Target", "Thirteen.Robust.Statement", "Thirteen.Classic.Statement",
    "Thirteen.Nest.Statement", "Thirteen.Nest.RationalStatement",
    "Thirteen.Integral.Statement", "Thirteen.OneEven.Statement",
    "Thirteen.OneEven.IntegerStatement", "Thirteen.Questions",
    "Thirteen.Gaussian.Statement", "Thirteen.Tau.Statement", "Claims"
]
pairs = {"Claims.main":"Smale13.outgrows_powers",
         "Claims.rates":"Smale13.estimates",
         "Claims.planar":"Thirteen.Smale.general",
         "Claims.lienard":"Thirteen.Smale.lienard",
         "Claims.radial":"Thirteen.Robust.grid_bound",
         "Claims.classical":"Thirteen.Classic.grid_bound",
         "Claims.quadratic":"Thirteen.Classic.OneEven.grid_bound",
         "Claims.gaussian":"Thirteen.Gaussian.explicit_gaussian",
         "Claims.realRoots":"Thirteen.Tau.real_counterexamples",
         "Claims.integerCoefficients":"Thirteen.Tau.integer_counterexamples"}

def prepare(binary,pkg,work):
    work.mkdir(exist_ok=False,parents=True)
    def exe(name):
        return binary/(name+(".exe" if os.name=="nt" else ""))
    deps, about=upstream.paths(formal,pkg,exe("lean"))
    print(about,flush=True)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[work,*deps])),
             LEAN_ABORT_ON_PANIC="1")
    for i,mod in enumerate(inputs):
        root = here if mod=="Claims" else formal
        path=Path(*mod.split(".")).with_suffix(".lean")
        source=(root/path).read_bytes()
        for name in re.findall(r"^(?:public )?import ([\w.]+)",source.decode("utf8"),re.M):
            if not (name.startswith("Mathlib.") or name in inputs[:i]):
                raise ValueError("Unexpected statement import "+name)
        print(hashlib.sha256(source).hexdigest(),mod,flush=True)
        (work/path.parent).mkdir(exist_ok=True,parents=True)
        (work/path).write_bytes(source)
        subprocess.run([exe("lean"),"-j2","--trust=0","-DautoImplicit=false",
                        "-DwarningAsError=true","-o",path.with_suffix(".olean"),path],
                       cwd=work,env=env,check=True)
    ref=work/"claims.ndjson"
    with ref.open("xb") as f:
        subprocess.run([exe("leanexport"),"Claims","--",*pairs],stdout=f,
                       cwd=work,env=env,check=True)
    return ref

if __name__=="__main__":
    binary,pkg,proof,work=(Path(s).resolve() for s in sys.argv[1:5])
    ref=prepare(binary,pkg,work)
    if "--reference-only" not in sys.argv[5:]:
        import structure
        structure.compare(ref,proof,pairs)
