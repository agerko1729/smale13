"""Optional check connecting the article theorem to both questions and to interior nesting.

Usage: python consequences.py LEAN_BIN PACKAGES STRICT_BUILD NEW_DIRECTORY [CHECKER ...]
Run formal/recheck.py first. Set THIRTEEN_UPSTREAM as for that build.
By default all four programs check the resulting proof. The first two targets
give the exact same export as proof/Article.ndjson.xz. Two more targets
apply this same theorem. Like the main article check, this exact comparison
requires a matching serializer and build. The two additional theorem types
are also compared with the independent definitions below, using structure.py.
"""
import argparse
import hashlib
import lzma
import os
from pathlib import Path
import subprocess
import sys
import time

import article
import structure
from article import require, prepare, source, CHECKERS
sys.path.insert(0, str(article.FORMAL))
import upstream
from upstream import sha

parser = argparse.ArgumentParser(description=__doc__)
for opt in ("bin", "packages", "build", "out"):
    parser.add_argument(opt, type=Path)
parser.add_argument("checkers", nargs="*")
args = parser.parse_args()
checks = args.checkers or list(CHECKERS)
if set(checks) - CHECKERS.keys() or len(set(checks)) != len(checks):
    parser.error("Select distinct programs from " + ", ".join(CHECKERS))
tools, pkg = args.bin.resolve(), args.packages.resolve()
build, out = args.build.resolve(), args.out.resolve()
repo = article.FORMAL.parent
os.environ["LEAN_ABORT_ON_PANIC"] = "1"

def exe(name):
    return tools / (name + (".exe" if os.name == "nt" else ""))

for name in ("lean", "leanexport", *checks):
    require(exe(name).is_file(), "Missing program " + name)

expected = """module
public import ArticleStatement
public import Thirteen.Questions

@[expose] public section
noncomputable section
namespace Smale13.Article
def Negative : Prop := ¬ Thirteen.Smale.GeneralBound ∧ ¬ Thirteen.Smale.LienardBound
def Nested : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
    let b := (d : ℝ) ^ (c * Real.sqrt (Real.log (Real.log d)))
    (∃ V : Fin 2 → MvPolynomial (Fin 2) ℝ, (∀ j, (V j).totalDegree = d) ∧
      ∃ N : ℕ, b < N ∧ ∃ C : Fin N → Set Plane, Function.Injective C ∧
        (∀ i, Hyperbolic (fun z j => MvPolynomial.eval z (V j)) (C i)) ∧
        Radial C ∧ Enclosed C) ∧
    (∃ f, Lienard d b f) ∧
    (Odd d → ∃ f, Lienard d b f ∧
      0 < f.coeff 2 ∧ ∀ j : ℕ, Even j → j ≠ 2 → f.coeff j = 0)
end Smale13.Article
""".encode("utf-8")

def get(modules):
    return {
        module: (repo / "formal" / source(module)).read_bytes()
        for module in modules.split()
    }

refs = get("ArticleStatement Thirteen.Classic.Statement Thirteen.Robust.Statement Thirteen.Questions")
refs["Interpretation"] = expected
full = get("ArticleStatement Article Article.Growth Article.Nesting Article.Consequences")
prefix = "Smale13.Article."
pairs = {prefix + "Negative": prefix + "smale", prefix + "Nested": prefix + "with_interiors"}
names = [article.STATEMENT, article.THEOREM, *pairs.values()]
reference = out / "ref" / "types.ndjson"
proof = out / "proof.ndjson"
out.mkdir(parents=True, exist_ok=False)
deps, provenance = upstream.paths(article.FORMAL, pkg, exe("lean"))
article.validate_build(build, exe("lean"), provenance, sha)
print(provenance, flush=True)
print("Runner SHA-256", sha(Path(__file__)))
print("Type comparison program SHA-256", sha(Path(structure.__file__)))
# Export the shared proposition first in both environments so that shared
# expressions from its dependencies retain the same binder annotations.
prepare(reference.parent, refs, deps, exe, reference, [article.STATEMENT, *pairs])
prepare(out / "full", full, [build / "lib", *deps], exe, proof, names)
for modules, folder in ((refs, reference.parent), (full, out / "full")):
    for name, data in modules.items():
        require(data == (folder / source(name)).read_bytes(), "Changed source " + name)
print((out / "full" / "compile.log").read_text("utf8").rstrip())
print("leanexport Article.Consequences --", *names)
size, digest = 0, hashlib.sha256()
with lzma.open(repo / "proof" / "Article.ndjson.xz", "rb") as prev, proof.open("rb") as new:
    while block := prev.read(1 << 20):
        require(new.read(len(block)) == block, "Original article export changed")
        size += len(block)
        digest.update(block)
    require(bool(new.read(1)) and size == 444568240 and digest.hexdigest() ==
            "a22b72ba856235834e0135f39ff098006b3985e2dfd87890a79b8df4026e35cc",
            "Unexpected distributed article proof")
print("Matched the entire article theorem and all its dependencies byte for byte.", size, "bytes")
for key, data in full.items():
    print("SHA-256", source(key), hashlib.sha256(data).hexdigest())


def check_types(ref, proof):
    """Match theorem types to the two closed propositions in the independent environment."""
    wanted = {tuple(k.split(".")): tuple(v.split(".")) for k, v in pairs.items()}
    terms, types, axioms = {}, {}, set()
    tables = ({}, {})

    def collect(name, kind, decl):
        if name in wanted:
            require(kind == "def" and decl["safety"] == "safe" and not decl["levelParams"],
                    "Unexpected reference definition")
            types[wanted[name]] = decl["value"]
        else:
            terms[name] = (kind, decl)

    ref_hash, ref_meta = structure.parse(ref, tables, collect)
    count = len(terms)
    require(len(types) == len(set(types.values())) == 2, "Expected two distinct types")

    def match(name, kind, decl):
        if kind == "axiom":
            axioms.add(name)
        if name in terms:
            require(terms.pop(name) == (kind, decl), "Different dependency " + str(name))
        if name in types:
            require(kind == "thm" and not decl["levelParams"] and decl["type"] == types.pop(name),
                    "Different theorem type " + str(name))

    proof_hash, meta = structure.parse(proof, tables, match)
    require(ref_meta == meta and not terms and not types, "Missing type or dependency")
    require(axioms == {("propext",), ("Quot", "sound"), ("Classical", "choice")},
            "Unexpected axioms")
    print("Statement export SHA-256", ref_hash)
    print("Proof export SHA-256", proof_hash)
    print("Proof export bytes", proof.stat().st_size)
    print("Structurally matched", count, "dependent declarations and both theorem types.")
    print("Only axioms Classical.choice, propext and Quot.sound.", flush=True)
    return proof_hash


proof_hash = check_types(reference, proof)
for name in checks:
    print("Running", name, "SHA-256", sha(exe(name)), flush=True)
    start = time.monotonic()
    with (out / (name + ".log")).open("xb") as log:
        subprocess.run([exe(name), *CHECKERS[name], proof], check=True, stdout=log,
                       stderr=subprocess.STDOUT, cwd=out, env=dict(os.environ, LEAN_PATH=str(out)))
    print(name, "exit 0 elapsed seconds", round(time.monotonic() - start, 1), flush=True)
require(sha(proof) == proof_hash, "Changed proof export")
print("Both results verified on the same export.")
