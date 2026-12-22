# The formal proof of Theorem 1.1

[Statement and definitions](formal/ArticleStatement.lean) · [Proof](formal/Article.lean) · [Rechecking instructions](formal/README.md) · [Local check reports](verification/README.md)

The [article](paper/smale13.pdf) and the Lean project prove the same cycle-count theorem by partly different arguments. References in the unchanged electronic supplement to the former Appendix B point here. The statement formerly printed in Appendix D is the linked source file, which imports only Mathlib.

## What the theorem says

`Smale13.Article.main` proves `Smale13.Article.Statement`. There are a real constant $c>0$ and an integer $d_0\ge1$ such that, for **every** integer $d\ge d_0$, each of the following constructions gives more than

$$d^{c\sqrt{\log\log d}}$$

distinct nested hyperbolic limit cycles in a single field.

1. Both components of a real planar polynomial field have total degree exactly $d$. The cycles are positive radial graphs, strictly ordered on every ray.
2. The classical Liénard field $\dot x=y-f(x),\ \dot y=-x$ has $f$ monic of degree $d$ with integer coefficients and $f(0)=f'(0)=0$.
3. When $d$ is odd, the Liénard field can also have $\lambda x^2$ as the only even term of $f$, with $\lambda$ a positive integer.

The same family of orbit images satisfies **all** the geometric requirements in each case.

- **Isolation.** Each image comes from a nonconstant periodic solution and has an open neighborhood disjoint from every other periodic orbit of the field.
- **Hyperbolicity.** Near a crossing on the negative vertical ray, every initial point has a transverse return with no intervening visit to the closed ray. The return map fixes the crossing and has a positive derivative different from one there.
- **Nesting.** In the Liénard cases each curve has a unique bounded complementary component containing the origin. Every inner curve and its interior lie in the interior of every outer curve.

Two [deductions from this theorem](formal/Article/Consequences.lean) extend its scope. `with_interiors` gives the same nesting by complementary components for the radial family. The [proof](formal/Article/Nesting.lean) divides the distance from the origin by the radius of the curve on the same ray. The quotient extends continuously by zero at the origin and its strict sublevel set at one is the interior. `smale` rules out [both proposed power bounds](formal/Thirteen/Questions.lean), since the count [eventually exceeds](formal/Article/Growth.lean) every $A d^q$.

## Constants in the formal proof

Write $\mathcal D(x)=2^{2^{4^{x+6}}}$. The statement quantifies over $c$ and $d_0$. The proof takes $2^{-53}$ and $\max(1,\mathcal D(46))$ for all three cases. Its dependencies also give the stronger first row below.

| Cases | $c$ | Sufficient threshold | Approximate exponent at threshold |
|---|---|---|---|
| 1 and 2 | $2^{-41}$ | $\mathcal D(40)$ | $26.64$ |
| 3 | $2^{-53}$ | $\mathcal D(46)$ | $0.416$ |

Here $\log\log \mathcal D(x)=4^{x+6}\log 2+\log\log 2$. The first eligible odd degree in the second row is $\mathcal D(46)+1$.

In [Clique/Result.lean](formal/Thirteen/Clique/Result.lean), the three `grid_bound` theorems give $N>d^{2^{x-a}}$ whenever $x\ge v$ and $d\ge\mathcal D(x)$, with $(a,v)=(34,40)$ for cases 1–2 and $(46,46)$ for case 3, subject to oddness. For each $d\ge\mathcal D(v)$, `Clique.bound_degree` finds such an $x$ with

$$d^{\sqrt{\log\log d}/2^{7+a}}\le d^{2^{x-a}}.$$

These lemmas and the [isolation proofs](formal/Thirteen/Universal/Isolation.lean) occur in the single-theorem export. The separately named `grid_growth` corollaries and [`Smale13.estimates`](formal/Thirteen/Estimate.lean) occur in the larger export.

## How the construction works

**Alternating signs.** A [Fourier convolution](formal/Thirteen/Graph/Convolution.lean) encodes integer squaring. Let $T_0$ count all Boolean assignments to the wires. At an integer sample $s$ multiply the sum by $(-1)^s\exp(T_0(1-s^2))$. Each valid encoding of $a$ then contributes

$$(-1)^{s+a}\exp\bigl(T_0(1-(a-s)^2)\bigr).$$

At least one encoding has $a=s$, giving $e^{T_0}>T_0$. Each term with $a\ne s$ has magnitude at most one. This proves [strict alternating signs](formal/Thirteen/Graph/Gaussian.lean) before rescaling. The [partition identity](formal/Thirteen/Cross/Main.lean) and [grid recursion](formal/Thirteen/Clique/Grid.lean) control the cost of transferring these signs to a planar return displacement or to the difference of two lists of forward motions.

**Closing the Liénard orbits.** The upper excursions execute the two lists. Their lower axis crossings must match exactly. The [finite difference estimate](formal/Thirteen/Tuning/README.md) controls logarithms of distances between lower crossings, even when these distances are exponentially small. One intermediate value argument matches the crossings at one end of the interval of labels. The required value of the first parameter depends continuously on the second. Another intermediate value argument then equates the lengths of the two crossing intervals. At each interior sample the logarithmic estimates show that pairing equal lower crossings changes the label by a quantity tending to zero. The upper comparisons therefore retain their signs. The [quadratic even part](formal/Thirteen/OneEven/README.md) uses different polynomial profiles with the same matching test.

**Simple returns and isolation.** A small drift in the planar construction or a [cubic perturbation](formal/Thirteen/Variation/Cubic.lean) in the Liénard construction preserves the signs. A [critical-value argument](formal/Thirteen/Robust/Sard.lean) excludes a measure-zero set of parameters to obtain simple fixed points. [Approximation and dilation](formal/Thirteen/Integral/Main.lean) preserve the classical returns and give integer coefficients. [Local flow estimates](formal/Thirteen/Universal/Tracking.lean) force any nearby periodic orbit to cross a short transverse interval. The common crossing orientation permits at most one such crossing per orbit, and the simple fixed point is locally unique.

## What was checked

| Export | Scope | Local report |
|---|---|---|
| [Article.ndjson.xz](proof/Article.ndjson.xz) | `Smale13.Article.main` and its dependencies. Included in `Smale13-Lean.zip`. | [Main theorem](verification/article/report.txt) |
| Extended article export | The same proof followed by `smale` and `with_interiors`. | [Consequences](verification/consequences.txt) |
| [Smale13-proof.ndjson.gz](proof/Smale13-proof.ndjson.gz) | 32 targets, including the separate growth results and the [real-root counterexamples](formal/Thirteen/Tau/Statement.lean). Outside the ZIP. | [Full target list](verification/report.txt) |

The full export of the statement compiled in isolation matched the first 76,946,317 bytes of the article export. The theorem has exactly that statement as its type. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. The proof uses no `native_decide`. Four programs accepted the same export locally and [rejected a copy with an ill-typed proof](verification/article/invalid/summary.txt). Some implementations share code.

To recheck the article export from the repository root with Lean 4.35.0 and Python 3.10 or later, choose a fresh output directory and run

```sh
python3 verification/check_article.py "$(lean --print-prefix)/bin" article-test
```

This runs `leanchecker` using the recorded statement digest. The [source instructions](formal/README.md) explain how to compile the statement separately and run `lean4lean`, `leanchecker-paranoid` and `con-ron` as well.

| File | SHA-256 |
|---|---|
| Original `Smale13-Lean.zip` | `51b3d19eb07d8cf0d2c68cebf31fac0d0dfaff57b7cc64e1d220b939e2e901f4` |
| `Article.ndjson` after decompression (444,568,240 bytes) | `a22b72ba856235834e0135f39ff098006b3985e2dfd87890a79b8df4026e35cc` |

**Limits of the checks.** The larger export proves failure of the polynomial real-root bound for integer factors. The [Gaussian polynomial results](formal/Thirteen/Gaussian/Main.lean) give simple roots for every positive input length and a sparse representation of a positive multiple along a sequence of lengths. The written proof goes further by bounding the formula size for every sufficiently large input length and estimating coefficient sizes. These claims, the general transfers from roots to cycles, the shorter words, the conditional circuit lower bound, the search for integer coefficients and the constants of the written proof are outside the scope of these checks.

## Sources and credits

- The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin the software. See L. de Moura and S. Ullrich, [*The Lean 4 Theorem Prover and Programming Language*](https://doi.org/10.1007/978-3-030-79876-5_37), CADE 28 (2021), pp. 625–635, and the mathlib Community, [*The Lean Mathematical Library*](https://doi.org/10.1145/3372885.3373824), CPP (2020), pp. 367–381.
- For the `lean4lean` checker see M. Carneiro, [*Lean4Lean: Verifying a Typechecker for Lean, in Lean*](https://doi.org/10.4230/LIPIcs.TYPES.2025.2), TYPES 2025, LIPIcs 384 (2026), article 2.
- For Fourier transforms and integer multiplication see J. W. Cooley and J. W. Tukey, [*An Algorithm for the Machine Calculation of Complex Fourier Series*](https://doi.org/10.1090/S0025-5718-1965-0178586-1), Math. Comp. 19 (1965), pp. 297–301, and A. Schönhage and V. Strassen, [*Schnelle Multiplikation großer Zahlen*](https://doi.org/10.1007/BF02242355), Computing 7 (1971), pp. 281–292.
- The grid reduction draws on Claude (Anthropic), [*A $2^{o(n)}$ Time Algorithm for 3-SAT*, Appendices A–B](https://hexagonmath.org/pdf/2610.00577v1#page=30). The separate proof of [`Smale13.outgrows_powers`](formal/Thirteen/Solution.lean) adapts coordinate exchanges and interpolation from OpenAI, [*The Exponential Time Hypothesis Is False*, sections 2–4](https://github.com/openai/math/blob/42907c9e999cc00d6abe7a50bfc1023250edd1b9/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/paper.pdf), revised 25 October 2026. Neither proof assumes the algorithmic conclusions of these preprints.
- The [project accompanying the sextic lower bound](https://github.com/agerko1729/hilbert-16-sextic/tree/18650d019705695280f5e73edd4829f3880f2acf) supplied 53 unchanged modules. Some include code adapted from Gerko’s uniform-finiteness and TwoNests projects. See the [source credits](sources/README.md) and [license](formal/LICENSE-Sextic).

OpenAI Codex was used to develop the mathematical arguments, write and check the Lean proofs, review the literature and prepare the manuscript.
