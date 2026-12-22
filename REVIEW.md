# Electronic supplement for anonymous review

**Superpolynomially many limit cycles in planar polynomial systems**

This supplement contains the full Lean proof of Theorem 1.1, including the odd-degree assertion of Appendix A. It includes all project sources, the fixed package revisions and one compressed export of the theorem with every mathematical dependency. No external peer review is claimed.

## Start with the statement

Read [formal/ArticleStatement.lean](formal/ArticleStatement.lean). It imports only Mathlib. The proposition **Smale13.Article.Statement** gives the degree, the rate and the three conclusions. The same injective family satisfies the orbit, strong isolation, first-return and nesting conditions in each conclusion. The proof is [Smale13.Article.main](formal/Article.lean).

| Part of the article | Proof entry points |
|---|---|
| Scalar polynomial and signs | [Gaussian](formal/Thirteen/Gaussian/Main.lean) and [Graph](formal/Thirteen/Graph/Gaussian.lean) |
| Partition identity and grid | [Cross](formal/Thirteen/Cross/Main.lean), [Recurrence](formal/Thirteen/Boson/Recurrence.lean), [Clique](formal/Thirteen/Clique/Grid.lean) |
| Planar realization and nesting | [Word](formal/Thirteen/Word/Main.lean), [Pulse](formal/Thirteen/Pulse/Main.lean), [Robust](formal/Thirteen/Robust/Cycles.lean) |
| Liénard realization and nesting | [Lie](formal/Thirteen/Lie/Main.lean), [profiles](formal/Thirteen/Factory/Main.lean), [Nest](formal/Thirteen/Nest/Upgrade.lean) |
| Exact degree, integer coefficients and quadratic even part | [Integral](formal/Thirteen/Integral/Main.lean), [OneEven](formal/Thirteen/OneEven/Main.lean) |
| Growth rates and isolation | [All rates](formal/Thirteen/Clique/Result.lean), [strong isolation](formal/Thirteen/Universal/Isolation.lean) |
| Other conclusions | [Smale's questions](formal/Thirteen/Answers.lean), [real roots](formal/Thirteen/Tau/Main.lean) |

The exposition and the formal proofs use different intermediate arguments, as explained in Appendix B. The included export has **Smale13.Article.main** as its sole theorem target. The sources also prove other conclusions such as the failure of the real-root bound. Use **lake build Thirteen** to build the full collection.

## From Theorem 1.1 to Smale's two questions

[Article/Consequences.lean](formal/Article/Consequences.lean) applies **Smale13.Article.main** twice.

- **Smale13.Article.smale** refutes both [proposed bounds](formal/Thirteen/Questions.lean). The [growth proof](formal/Article/Growth.lean) shows that the rate eventually dominates any $A d^q$. It also checks that the stronger isolation condition implies isolation in the sense used in the questions.
- **Smale13.Article.with_interiors** gives Theorem 1.1 with nesting by bounded complementary components in every case. For the [radial proof](formal/Article/Nesting.lean), divide the distance to the origin by the radius of the curve in that direction. The quotient is continuous even where the choice of angle jumps. The points where it is less than one form the unique bounded component of the complement.

These two deductions are supplied as source files. Build them from the supplement root with **lake build +Article.Consequences**. The [separate check](verification/consequences.txt) confirms that the larger export begins with the entire distributed proof, byte for byte. It compares the two additional theorem types to independently compiled statements and runs the same four programs. To repeat it after the strict build below, use **verification/consequences.py** in place of **verification/article.py** and choose a new output directory. The exact comparison requires a matching build and serializer.

## Check the export

Use a trusted Lean 4.35.0 installation. Decompress [Article.ndjson.xz](proof/Article.ndjson.xz), then run **leanchecker --from-export Article.ndjson**. The checker uses the proof terms of all mathematical dependencies in the file. No local project or library binaries are needed.

Alternatively use Python 3.10 or later and the supplied script. From the root of the unpacked supplement, with the pinned toolchain on the path and a new directory name, run

~~~sh
bin="$(lean --print-prefix)/bin"
python3 verification/check_article.py "$bin" article-test
~~~

In PowerShell use

~~~powershell
$bin = Join-Path (lean --print-prefix) bin
python verification/check_article.py "$bin" article-test
~~~

This checks the supplied proof and statement digests, the theorem's type and the axioms. By default it calls **leanchecker**. The [recorded run](verification/article/report.txt) used four checking programs with some shared code. The only axioms were **propext**, **Classical.choice** and **Quot.sound**. The [negative control](verification/article/invalid/summary.txt) changed just one proof body in a copy.

## Build the theorem and compare its statement yourself

From the same directory with Lean and Lake on the path, run

~~~sh
lake exe cache get
lake build
~~~

The first command can download external dependencies. Lake uses the [pinned library revisions](lake-manifest.json). The default target is **Article**. With the mathematical libraries available, add **--packages .lake/packages** to the portable check to compile the statement by itself and compare the entire export of that statement against the proof. If generated names serialize differently on your system, rebuild and check both in the same environment.

For a strict build use two fresh directories, for example **checked** and **exported**.

~~~sh
bin="$(lean --print-prefix)/bin"
python3 formal/recheck.py "$bin/lean" .lake/packages checked 2
python3 verification/article.py "$bin" .lake/packages checked exported
~~~

In PowerShell use

~~~powershell
$bin = Join-Path (lean --print-prefix) bin
python formal/recheck.py "$bin/lean.exe" .lake/packages checked 2
python verification/article.py "$bin" .lake/packages checked exported
~~~

Use one worker instead of two if memory is limited. The second command compiles an independent statement without proof imports, compares it byte for byte with the beginning of the full export, and calls all four programs. Append **leanchecker** if only that program is available.

To compile the imported libraries as well, prior to both commands above use

~~~sh
python3 formal/bootstrap.py "$bin/lean" .lake/packages upstream 2
export THIRTEEN_UPSTREAM="$PWD/upstream"
~~~

The ProofWidgets JavaScript bundle must already be present in the package checkout. The toolchain is prebuilt. All approaches rely on the checking software and on the interpretation of the mathematical statements.

## Credits

The mathematical sources and the role of OpenAI Codex are described in the anonymous article. The proof uses Lean 4.35.0, Mathlib and 53 unmodified [sextic-project](https://github.com/agerko1729/hilbert-16-sextic/tree/18650d019705695280f5e73edd4829f3880f2acf) modules. Their [license](formal/LICENSE-Sextic) and internal credits, including earlier uniform-finiteness and TwoNests code, are retained. See also the [library license files](licenses/), [dependency build record](verification/upstream.json) and [source checks](verification/library-sources.txt).
