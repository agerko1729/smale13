# Superpolynomially many limit cycles in planar polynomial systems

[Read the article](paper/smale13.pdf) · [LaTeX source](paper/smale13.tex) · [Guide to the argument](PROOF-GUIDE.md) · [Lean proof guide](FORMAL-PROOF.md)

Theorem 1.1 rules out a universal power bound for both classes discussed in [Smale's Problem 13](https://www.fim.uni-passau.de/fileadmin/dokumente/fakultaeten/fim/lehrstuhl/muller/SmaleProblems1998.pdf#page=15). For every sufficiently large exact degree $d$, the number of nested hyperbolic limit cycles can exceed

$$d^{c\sqrt{\log\log d}}$$

for an absolute $c>0$. This holds for general planar polynomial fields and for classical Liénard systems with a monic integer primitive $f$ satisfying $f(0)=f'(0)=0$. In odd degrees the only even term of $f$ can be a positive multiple of $x^2$. Requiring $f$ to be an odd function would remove that term. No assertion under that further restriction is made.

## Inspect Theorem 1.1

1. Read the [complete definitions and statement](formal/ArticleStatement.lean). This file imports only Mathlib. The count, isolation, first returns and nesting refer to the same family of curves.
2. Read the [proof of Smale13.Article.main](formal/Article.lean). It chooses one constant and threshold and combines the three constructions in [Clique/Result.lean](formal/Thirteen/Clique/Result.lean).
3. Consult the [check report](verification/article/report.txt), [negative control](verification/article/invalid/summary.txt) and [explanation of the checks](verification/README.md).

Two [short deductions](formal/Article/Consequences.lean) apply this exact theorem. The first rules out both of Smale's bounds. The second shows that **all three families** are nested in the sense of bounded complementary components. See the [growth argument](formal/Article/Growth.lean), [radial argument](formal/Article/Nesting.lean) and [check report](verification/consequences.txt). To build these optional results, run **lake build +Article.Consequences**.

The example thresholds are extremely large. The argument gives no practical bound on the size of the field coefficients. The [formal proof guide](FORMAL-PROOF.md) explains the definitions, constants and differences between the formal and written arguments. The manuscript links here for the proof files. The single-theorem export certifies Theorem 1.1. The full sparse-product estimates, general transfers, shorter words, coefficient search of §7.8, explicit constants of §A.4 and conditional circuit lower bound are results of the written proof. The estimates in §4.2 concern the scalar factors.

The [latest response](review/response-3.pdf) describes the mathematical and editorial changes. [Previous responses](review/) refer to earlier versions. The checks recorded here are local. This repository makes no claim of journal submission, acceptance or independent review of the Lean proof.

## Build the main theorem

Start at the repository root with the [pinned Lean 4.35.0 toolchain](lean-toolchain) on the path. The [project](lakefile.toml) uses the exact library revisions in [lake-manifest.json](lake-manifest.json).

~~~sh
lake exe cache get
lake build
~~~

The default target is **Article**. The first command obtains available library binaries to shorten the build. With a complete source checkout, the build can also compile dependencies. The build prints the axioms for the article theorem. To inspect them after a cached build, run

~~~sh
lake env lean --root=formal --trust=0 -DautoImplicit=false -DwarningAsError=true formal/Article.lean
~~~

## Check the proof without building the project

The [stand-alone proof](proof/Article.ndjson.xz) contains the theorem with all its mathematical dependencies. With Lean 4.35.0 and Python 3.10 or later, choose a new output directory and run

~~~sh
python3 verification/check_article.py "$(lean --print-prefix)/bin" article-test
~~~

In PowerShell use

~~~powershell
$bin = Join-Path (lean --print-prefix) bin
python verification/check_article.py "$bin" article-test
~~~

By default this runs **leanchecker**. The wrapper also checks the statement digest, the theorem's type and the exported axioms. Append **--packages .lake/packages** to compile the statement yourself in an empty directory with pinned library imports. For direct checking without a Python wrapper, decompress the XZ file and use **leanchecker --from-export Article.ndjson**.

## Other files

- [Rebuild instructions](formal/README.md) cover the stricter source build, independent statement comparison and all four checking programs.
- [Related results](formal/Thirteen/Target.lean) give the failure of every power bound and explicit quantitative refinements. The [larger export](proof/Smale13-proof.ndjson.gz) has 32 named results, including the [real-root counterexamples](formal/Thirteen/Tau/Statement.lean).
- [Sources and credits](sources/README.md) document the seven projects surveyed, the 53 imported modules, older sources, pinned revisions and the [upstream licenses](licenses/). The article includes the mathematical bibliography and a disclosure of AI assistance.
- [Manuscript files](paper/) include eight vector figures. Run pdfLaTeX or XeLaTeX on **smale13.tex** from that directory until references settle. Allow three passes. The bibliography is included in the source. The [response](review/) compiles independently from **response-3.tex**.
- [Numerical examples](checks/formula_examples.py) reproduce the matching coefficients, sample margins and degree comparisons. An [exact series calculation](checks/word_example.py) illustrates the forward maps in Remark 6.3. For Figure 6, the [excursion calculation](checks/excursion_example.py) gives the exact integral in §7.4 and compares the formula for the lower crossing's derivative with numerical integration. [Word cancellation tests](checks/moments_example.py) cover Lemma 6.4. [Two further examples](checks/transfer_examples.py) test the root perturbation and the binary encoding in §4.3. All five programs require only the Python standard library. They illustrate the written proof on finite examples.

## Prepare the review files

From the repository root, run **python3 make_review.py review-files** with a new directory name. The [packaging script](make_review.py) writes the article PDF, a nine-file LaTeX source ZIP, the [Lean supplement](REVIEW.md) as a separate ZIP, the response PDF and SHA-256 hashes. **Smale13-review-3.zip** combines these four files and the checksum list. The paper has no byline. Its proof link identifies this public repository. The package omits Git metadata and the earlier replies. The [proof guide](FORMAL-PROOF.md) supersedes references in the original supplement to Appendices B and D and records the digest of the unchanged supplement. The 32-result export is available separately in this repository. Recompression may change an archive digest without changing any of its files.

The supplied figures require no further processing. The optional [plotting scripts](paper/figures/) use Python and ReportLab. Give **schematics.py** a destination directory for its four PDFs. Give **gaussian.py**, **rectangle.py**, **excursion.py** and **contacts.py** a destination PDF filename apiece. They embed Windows font subsets by default, or Liberation fonts from the directory set in **PLOT_FONTS**. No plot is used as input to the proof.
