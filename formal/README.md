# Rechecking the result

The formalization uses [Lean 4.35.0](lean-toolchain). The [manifest](lake-manifest.json) fixes the external package commits, including [Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). The project includes the required unmodified `Sextic` sources and their [license](LICENSE-Sextic). Unless otherwise indicated, commands start in the directory containing this README. Python scripts require Python 3.10 or newer and use the standard library.

## The complete theorem of the article

[ArticleStatement.lean](ArticleStatement.lean) defines the main proposition using only Mathlib. Its [proof](Article.lean) takes the common constant $2^{-53}$. It counts cycles with strong isolation, transverse first returns of positive multiplier different from one, and strict nesting. The common threshold is $\max(1,2^{2^{4^{52}}})$.

The [root project](../lakefile.toml) builds this theorem with **lake build**. The project in the present directory separately builds **Thirteen**, the collection of results used by the theorem, using the same package pins. Choose one directory for the libraries. If you have built from the repository root, use **../.lake/packages** wherever the commands below use **.lake/packages**.

For the full source test, first build with **recheck.py** as described below. Then, working from this directory, run

~~~sh
bin="$(lean --print-prefix)/bin"
python3 ../verification/article.py "$bin" .lake/packages checked article-test
~~~

For a build named **fresh** with recompiled dependencies, replace **checked** by **fresh** and keep **THIRTEEN_UPSTREAM** set as for the build. This compiles [ArticleStatement.lean](ArticleStatement.lean) on its own in an empty project. In a second empty project it recompiles that statement together with [Article.lean](Article.lean), using the strictly rebuilt imports. [The script](../verification/article.py) serializes the statement first, compares the prefix with the separate export, verifies the theorem type and allowed axioms, and runs all four checkers on the proof. Append a checker name to select just that one. **--export-only** omits all external proof checks. **--reuse** requires unchanged validated inputs and exports.

If using the distributed [XZ export](../proof/Article.ndjson.xz), run

~~~sh
python3 ../verification/check_article.py "$bin" article-portable \
    leanchecker lean4lean leanchecker-paranoid con-ron --packages .lake/packages
~~~

Omit **--packages .lake/packages** to run this without any mathematical library checkout or build. That mode uses the supplied statement digest. With **--packages**, the script independently compiles the statement and compares the bytes. To test rejection of a proof with a deliberate error, after a full run of **article.py** use

~~~sh
python3 ../checks/change_article.py "$bin" article-test invalid-main
~~~

The two Lean files for Theorem 1.1 are outside the 333 modules counted in the source build of **Thirteen**. Their checks and digests are in a [separate report](../verification/article/report.txt).

## Two additional Smale statements

[Thirteen/Target.lean](Thirteen/Target.lean) imports just mathematical library modules. It has no hypotheses concerning the existence of any auxiliary constructions. The two relevant types are `Smale13.Result` and `Smale13.Quantitative`. Their inhabitants are [Smale13.outgrows_powers](Thirteen/Solution.lean) and [Smale13.estimates](Thirteen/Estimate.lean). For the stronger quantitative versions with hyperbolicity and nesting also inspect [the general](Thirteen/Robust/Statement.lean) and [classical](Thirteen/Nest/Statement.lean) definitions used in [Clique/Result.lean](Thirteen/Clique/Result.lean).

Review the [proof guide](../PROOF-GUIDE.md) and [source survey](../sources/README.md). The build and checks reported here are local. The interpretation of the statements and the manuscript still need human peer review.

## Check the 32-result export without a project build

The file in the [proof directory](../proof/) named `Smale13-proof.ndjson.gz` contains one Lean export. The [report](../verification/report.txt) gives its uncompressed length and digest, the target list, the statement digest, the checker executable digests and the results. Obtain a matching Lean 4.35.0 toolchain from a trusted source. For example, in PowerShell set `$bin` to the full path to its `bin` directory and `$file` to the downloaded gzip file.

~~~powershell
$bin = Join-Path (lean --print-prefix) bin
$file = "../proof/Smale13-proof.ndjson.gz"
python ../verification/check_export.py "$bin" "$file" proof-test leanchecker
~~~

A POSIX shell equivalent is

~~~sh
bin="$(lean --print-prefix)/bin"
file="../proof/Smale13-proof.ndjson.gz"
python3 ../verification/check_export.py "$bin" "$file" proof-test leanchecker
~~~

Use a new directory for `proof-test`. Omitting the final checker argument requests `leanchecker`, `lean4lean`, `leanchecker-paranoid` and `con-ron`. Each executable must be in the specified directory. These are four checking programs, with some shared implementations. The wrapper checks the exported axioms, statement digests and theorem types. It can run without the project's compiled files. For direct use, decompress the gzip file and run the checker yourself.

~~~sh
leanchecker --from-export proof.ndjson
~~~

**What this verifies.** The mathematical proof bodies in the export and their transitive dependencies are rechecked. The wrapper reads the expected statement fingerprint from the supplied report. To compare it with your own separately compiled statement, first read `Target.lean`, prepare the pinned packages, then run

~~~sh
python3 ../verification/bind.py "$bin" .lake/packages proof-test/proof.ndjson reference-test
~~~

This executes no project proof modules. Only the target source and library imports are compiled or loaded. The [comparison](compare.py) checks the entire statement prefix including its dependent library declarations and requires both theorem types to be the corresponding statement constants. If differences in generated identities affect serialization on a different platform, rebuild the proof and statement there and compare them in the same environment.

### Additional comparisons

[Claims.lean](../verification/Claims.lean) states the types of ten selected theorems. They include the two direct answers to Smale, the nesting and hyperbolicity results with explicit integer exponents, and the real-root results. To compare these types and their dependencies against the same export, run

~~~sh
python3 ../verification/claims.py "$bin" .lake/packages proof-test/proof.ndjson extra-test
python3 ../verification/paths.py proof-test/proof.ndjson
~~~

The first command compiles only statement modules in a fresh directory. Its [structural comparison](../verification/structure.py) aligns the indexes in two differently ordered exports. It allows the names of bound variables and the implicit versus instance implicit binder annotations to differ. The two main statements also have the stricter byte-for-byte comparison above. The second command traces explicit dependencies of the two main proofs. These checks complement the kernel check. See the [statement comparison](../verification/claims.txt) and [dependency paths](../verification/paths.txt).

## Rebuild using the pinned packages

With Lean and Lake on the path, a usual project build can use

~~~sh
lake exe cache get
lake build Thirteen
lake env lean Audit.lean
lake env lean --run Replay.lean
~~~

The cache command requires network access if dependencies are missing. You can also supply a directory of prepared package checkouts from another project using the same manifest. Keep the pinned revisions. In particular, there is no need to update the mathematical libraries to a newer release.

For the stricter build that writes a source digest report, with existing package binaries, run

~~~sh
bin="$(lean --print-prefix)/bin"
python3 recheck.py "$bin/lean" .lake/packages checked 2
python3 external.py "$bin" .lake/packages checked exported
~~~

In PowerShell use

~~~powershell
$bin = Join-Path (lean --print-prefix) bin
python recheck.py "$bin/lean.exe" .lake/packages checked 2
python external.py "$bin" .lake/packages checked exported
~~~

Use fresh output directories. `recheck.py` compiles only the import closure of the root `Thirteen` from source at trust level zero, disallowing implicit parameters and treating warnings as errors. It verifies the statement imports, the source and build digests, the allowed axioms and the replay. Change the worker count `2` to `1` if memory is tight. To resume an interrupted compile, preserve all the inputs and append `--resume`. The script validates each previously completed module.

`external.py` independently recompiles and exports `Target.lean` in an empty project directory, exports both statements and their theorems together with additional targets, compares the bytes, examines the axioms and calls the checkers. Explicit checker names after the last path select a subset. Use `--reuse` only to repeat a check of the same, digest-validated exports.

## Recompile external dependencies too

[bootstrap.py](bootstrap.py) discovers the entire source import closure with Lean's header parser. It verifies package revisions and membership of every external source file in the tracked checkout. It then rebuilds the external Lean modules with `--trust=0` in an empty library directory. The toolchain itself is prebuilt. The ProofWidgets JavaScript bundle in `.lake/packages/proofwidgets/widget/js` must already be available. Its digests are recorded.

~~~sh
python3 bootstrap.py "$bin/lean" .lake/packages upstream-test 2
export THIRTEEN_UPSTREAM="$PWD/upstream-test"
python3 recheck.py "$bin/lean" .lake/packages fresh 2
python3 external.py "$bin" .lake/packages fresh fresh-export
~~~

~~~powershell
python bootstrap.py "$bin/lean.exe" .lake/packages upstream-test 2
$env:THIRTEEN_UPSTREAM = (Resolve-Path upstream-test).Path
python recheck.py "$bin/lean.exe" .lake/packages fresh 2
python external.py "$bin" .lake/packages fresh fresh-export
~~~

Both `bootstrap.py` and `recheck.py` validate progress if interrupted and rerun with `--resume`. With `THIRTEEN_UPSTREAM` set, the scripts use only the rebuilt dependency library and the Lean distribution, in addition to their specified project directory. New binary digests need not match across computers. Always compare the statements and check the resulting proofs. Do not run resource-intensive simultaneous builds on a low-memory machine.

## Extra controls and records

- [Project replay and public declarations](../verification/verification.txt) list the mathematical statements, axiom audits and exact input digests. Replay starts with a trusted library environment and checks the project declarations. The separate full-export checks also check the mathematical dependencies of the stated theorems.
- [Checker controls](../checks/check_controls.py) compile two valid trivial theorems, change one proof to a term of the wrong type, and require every checker to report a type mismatch. A separate change of statement and a change of type must fail the comparison. See the [control results](../verification/controls/summary.txt).
- [Full proof controls](../checks/change_proof.py) make two separate copies of the real export and give one of the two main theorems a body of the wrong type in each copy. Both statements and both theorem types still match the reference. The script requires every checking program to report a type mismatch at the changed theorem.

~~~sh
python3 ../checks/check_controls.py "$bin" controls
python3 ../checks/change_proof.py "$bin" exported wrong-proofs
~~~

The [proof export report](../verification/report.txt) permits precisely `propext`, `Classical.choice` and `Quot.sound`. It assumes no new mathematical axiom or verified result from a computer search. Acceptance depends on the proof checkers and the intended meanings of the standard mathematics in the statements.
