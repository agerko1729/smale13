# What was checked

## Theorem 1.1

The [complete statement](../formal/ArticleStatement.lean) imports only Mathlib. Read the definitions of periodic orbit, isolation, first return, hyperbolicity and nesting before relying on checker output. The [proof](../formal/Article.lean) uses the quantitative construction and concludes all three cases with a common growth constant and degree threshold.

- The [single-theorem report](article/report.txt) and [digests](article/digests.json) describe the [full export](../proof/Article.ndjson.xz). It contains 59,916 safe declarations, including the dependencies of the proof. The [Lean compilation log](article/compile.log) records the axioms of the theorem.
- The [test from source](article.py) compares the first 76,946,317 bytes to the **entire** export of the statement compiled in isolation. It checks that the final declaration is a theorem of exactly that type. The four checking programs recheck all the exported mathematical dependencies.
- For the [negative control](article/invalid/summary.txt), a copy was made with only the theorem's proof body replaced by a term of the wrong type. The independent statement and type still matched. Each program rejected the copy at the changed theorem.
- The [portable test](check_article.py) uses the supplied digest by default. Add the packages option for an independent statement build. See [reproduction instructions](../formal/README.md).

The uncompressed export for Theorem 1.1 has 444,568,240 bytes. Its SHA-256 is

~~~text
a22b72ba856235834e0135f39ff098006b3985e2dfd87890a79b8df4026e35cc
~~~

## The 32-result export

The checks below apply to the separate [export of 32 results](../proof/Smale13-proof.ndjson.gz). It includes the two stand-alone [Smale statements](../formal/Thirteen/Target.lean), of which **Result** and **Quantitative** count strongly isolated orbits. The [proof guide](../PROOF-GUIDE.md) explains how these and the more detailed geometric statements are connected. This export does not include the single combining theorem in **Article.lean**.

| Record | What it checks |
|---|---|
| [Proof and checker report](report.txt) | Four programs accepted one export of 32 named theorems with their dependencies. The report gives the theorem names, exact byte count, executable hashes, proof digest and statement digest. |
| [Source build, replay and axiom report](verification.txt) | 333 project modules built from source. Replay checked 5,936 declarations, including 4,295 theorems. The report prints the public statements and lists the axioms used by 54 selected results. |
| [Dependency source check](library-sources.txt) and [module record](upstream.json) | All 3,636 external Lean source files recompiled outside the prebuilt toolchain and all 53 imported sextic files match the pinned Git blobs. The library record gives the compilation flags and artifact hashes. |
| [Comparison build](comparison/report.txt) and [its sources](comparison/verification.txt) | A separate project build used existing library binaries. [All three differing lines](comparison/differences.txt) concern generated names for bound variables in one Mathlib proof. |
| [Ten independently compiled types](claims.txt) | Structural comparison against [Claims.lean](Claims.lean) and all its exported dependencies. Includes both questions, the nested hyperbolic examples and the auxiliary real-root results. |
| [Paths through the declarations](paths.txt) | Shows which algebraic reductions give the two main theorems, and where both use the same dynamical results. |
| [Two deliberate errors in the full proof](wrong-proofs/summary.txt) | All four programs rejected each copy with one changed proof body. Both statement types were still correct. |
| [Small checker controls](controls/summary.txt) | A valid input passes. Changes to the statement or to the theorem type fail the comparison. A wrong proof fails the kernel checks. |

The full export has exactly the axioms `propext`, `Classical.choice` and `Quot.sound`. It has no unsafe definition, new axiom or declaration standing in for an unfinished proof. The logs for [leanchecker](leanchecker.log), [lean4lean](lean4lean.log), [leanchecker-paranoid](leanchecker-paranoid.log) and [con-ron](con-ron.log) accompany the checker report. Some implementations share code. The programs count declarations differently, in particular when constructors and recursors are generated from inductive types. The tests use program exit status and the identity of the input file.

The [comparison of builds](diff_exports.py) finds differences in three of 8,727,795 lines. In both builds the first 76,810,678 bytes of the proof match the export of the two main statements compiled separately. All three differences occur later. They change numerical suffixes in generated names, leaving every reference to a variable unchanged. Each complete export went through all four checks.

## How the proofs are tied to the questions

1. Compile only `Target.lean` in an empty project with the mathematical libraries. Export its two propositions with all their dependencies. Require that the full export starts with these exact bytes. Require each main theorem's type to be the corresponding proposition constant. The [binding script](bind.py) repeats this test against a supplied proof.
2. Compile eleven statement-only modules and `Claims.lean` in another empty project. [Compare](structure.py) the ten distinct theorem types and every exported dependency by the structure of the Lean expressions. This optional comparison allows index changes, renaming bound variables and the two annotations for implicit arguments. A change in the order of export changed implicit-argument annotations in one library proof about root multiplicity. The two main statements pass the separate byte-for-byte test.
3. Recheck the proofs themselves. The [portable checker](check_export.py) needs the compressed proof, the verification files and a compatible Lean toolchain. It does not need any precompiled mathematical library or project module. Full-export checking includes the proof bodies of the imported mathematical results that the target proofs use.

## Qualifications

- The Lean distribution is prebuilt. The checks rely on the specified proof checkers and on the mathematical interpretation of the definitions. The manuscript and claims have no external peer review.
- Replay of the project alone begins with the external library environment. It leaves six compiler-generated `_unsafe_rec` entries outside replay. None is in the proof export. Two modules generated different proofs at the identical type `Thirteen.Boson.cost.eq_def`. Replay checks the second body under a fresh name in addition to checking the first body. No project axiom is permitted.
- On deliberately invalid inputs `lean4lean` reports an error in its diagnostic printer, switches to the raw printer and reports a kernel type mismatch at the altered theorem. The control requires that diagnostic and a failing exit code. The original proof is checked with `LEAN_ABORT_ON_PANIC=1`.
