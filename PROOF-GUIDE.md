# A guide to the proof

[Smale's Problem 13](https://www.fim.uni-passau.de/fileadmin/dokumente/fakultaeten/fim/lehrstuhl/muller/SmaleProblems1998.pdf#page=15) asks whether an absolute power of the degree bounds the number of limit cycles. Read the [manuscript](paper/smale13.pdf) for the argument and the [stand-alone statement of Theorem 1.1](formal/ArticleStatement.lean) for the precise interpretation.

There are two ways to compress an oscillating scalar function, and two ways to make it govern plane trajectories. The proof of the negative answer needs only one compression and one realization. The Liénard example alone already refutes a general bound by the **maximum** component degree. The other construction gives a separate, shorter proof for general planar fields and makes every cycle a radial graph.

There is also a short route from the classical examples to **integer** planar examples with both component degrees exactly $d$. For $d>1$, put $u=x,\ v=x+y$. The new field is
$$
        \dot u=v-u-f(u),\qquad \dot v=v-2u-f(u).
$$
The linear change preserves the first-return multiplier, isolation and nesting. This observation is independent of the proof using radial graphs.

## The count to keep in mind

Pick a positive integer $n$. The scalar polynomial is
$$
  P_n(X)=\sum_{a=0}^{2^n-1}(-1)^a4^{-a^2}X^a.
$$
At $0\le j\le 2^n-1$, divide $P_n(16^j)$ by $(-1)^j4^{j^2}$. The term at $a=j$ is one. The two signed tails each lie between $-1/4$ and zero, giving a margin of at least $1/2$. The intermediate value theorem puts a root between successive samples. There are as many roots as the degree, so they are simple.

Using one motion for every monomial would give no growth advantage. What matters is the size of a formula that computes the polynomial using **unshared** sums and products. The exponents and scalar coefficients can be huge. We pay for the number of additions, multiplications and elementary motions, and track the cost of encoding the exponents separately.

## Four steps of the written argument

1. **Encode the square.** Section 2 cuts the digits of $a$ into rows. Each row defines a polynomial of degree $<g$. Interpolating the square of their weighted sum at $2g$ small integers gives a sum for $a^2$. Exponentiating turns this sum into a product of scalars. The only shared variables are the values transmitted from each row to each interpolation node. They are encoded by integer partitions.
2. **Remove equality constraints.** Sections 3–4 replace the two diagonal equalities in a rectangle by a sum of coefficients. Each coefficient has a decomposition by rows and another by columns. Their required weights add up to twice the original weight. In each term take the cheaper direction for the entire grid. This halves the number $M$ of labels without increasing total weight $E$. The logarithm of the number of label choices is $O(\sqrt{ME})$ by the partition bound. Summing the actual costs on a path, including those of all intermediate tables, gives $\log S=O(n/\sqrt{\log n})$, with product of arities $R\le n^{1/4}$.
3. **Make a return map oscillate.** For general fields, Section 5 uses differences of Lie brackets to multiply functions of a real variable. Each exponential flow is approximated by three flows with affine numerator and denominator. Angular pulses execute them successively on a thin annulus. Clearing denominators gives a single polynomial field of degree $O(SR^3)$. Each simple zero becomes a transverse hyperbolic return. For classical Liénard fields, Sections 6–7 achieve the same logarithmic degree bound using two lists of positive motions.
4. **Choose the degree.** Each sufficiently large $n$ gives $2^n-1$ distinct cycles within a sufficient degree of $\exp(O(n/\sqrt{\log n}))$. Use $n$ proportional to $(\log d)\sqrt{\log\log d}$ with a sufficiently small constant. Exact degree is achieved by a time change in the first construction. In the Liénard construction, rational approximation and dilation give a monic integer primitive of the prescribed degree.

Stopping the grid reductions early in Section 4.2 gives a sum of products of sparse polynomials. Corollary 4.2 refutes Koiran's polynomial bound on the number of distinct real roots. The text identifies two other polynomial bounds it rules out and two superpolynomial estimates it leaves open. In fact the example has just one rational root. The alternative construction in the Lean project uses coordinate exchanges and interpolation of low-order Taylor coefficients. It proves the failure of every power bound for the cycle count by a different route.

## Why the classical case is difficult

On each side of the vertical axis the solution consists of an upper and a lower graph. A list of positive motions runs along the upper graph. To join the two sides one must match **both** pairs of endpoints. The lower endpoints can be exponentially closer to each other than the errors in an ordinary approximation.

Two parameters give *exact* equality of the lower endpoints at two reference heights. Estimating the relative change of the remaining tiny distances shows that, between those heights, the lower match changes the height label by an amount tending to zero. The other match then retains the oscillations of the prescribed difference. Equation (7.9) identifies the actual first return and its derivative. Lemma 7.4 controls the tiny lower interval and Lemma 7.5 controls the change of height label.

For an odd target degree, Appendix A forces the even part of the primitive to be a positive multiple of $x^2$. The resulting polynomial generally has no odd symmetry. That is consistent with the family displayed by Smale.

## Reading the formalization

| Question | Lean sources |
|---|---|
| Where is Theorem 1.1 in full? | [Mathlib-only statement](formal/ArticleStatement.lean), [proof](formal/Article.lean), [single-theorem export and digest report](verification/article/report.txt) |
| How does this very theorem imply both answers and nesting by interiors? | [Deduction](formal/Article/Consequences.lean), [comparison with every power](formal/Article/Growth.lean), [interiors of radial graphs](formal/Article/Nesting.lean) |
| What exactly is counted? | [Target](formal/Thirteen/Target.lean), [Questions](formal/Thirteen/Questions.lean) |
| What proves the two statements? | [Solution](formal/Thirteen/Solution.lean), [Estimate](formal/Thirteen/Estimate.lean), [Answers](formal/Thirteen/Answers.lean) |
| How are many alternate signs made cheaply? | [Gaussian signs](formal/Thirteen/Graph/Gaussian.lean), [network](formal/Thirteen/Graph/Main.lean), [grid assignment](formal/Thirteen/Assign/Main.lean) |
| Where is the four-partition identity? | [Scalar orthogonality](formal/Thirteen/Cross/Kernel.lean), [two decompositions](formal/Thirteen/Cross/Main.lean), [partition costs](formal/Thirteen/Boson/Cost.lean) |
| Is the cost of expansion paid at every level? | [Grid contraction](formal/Thirteen/Clique/Grid.lean), [recurrence](formal/Thirteen/Boson/Recurrence.lean), [degree budgets](formal/Thirteen/Clique/Apply.lean) |
| How are the alternate signs obtained independently of that identity? | [Interpolation](formal/Thirteen/Contraction/Main.lean), [alphabet refinement](formal/Thirteen/Alphabet/Mesh.lean), [recursion](formal/Thirteen/Recurse/Main.lean) |
| How are scalar motions realized by one planar field? | [Words](formal/Thirteen/Word/Main.lean), [angular pulses](formal/Thirteen/Pulse/Main.lean), [field](formal/Thirteen/Robust/Field.lean), [cycles](formal/Thirteen/Robust/Cycles.lean) |
| How are two forward motions closed in a Liénard field? | [Positive words](formal/Thirteen/Lie/Main.lean), [profiles](formal/Thirteen/Factory/Main.lean), [finite-chord estimates](formal/Thirteen/Tuning/README.md), [count](formal/Thirteen/Classic/Count.lean) |
| Why are the cycles distinct, nested, hyperbolic and strongly isolated? | [Radial graphs](formal/Thirteen/Robust/Statement.lean), [classical geometry](formal/Thirteen/Nest/Statement.lean), [perturbation](formal/Thirteen/Nest/Upgrade.lean), [isolation](formal/Thirteen/Universal/Isolation.lean) |
| How are integer coefficients and the restricted even part obtained? | [Dilation and rounding](formal/Thirteen/Integral/Main.lean), [restricted construction](formal/Thirteen/OneEven/README.md), [final rates](formal/Thirteen/Clique/Result.lean) |
| What about the real $\tau$-conjecture? | [Real and integer coefficient statements](formal/Thirteen/Tau/Statement.lean), [conclusions](formal/Thirteen/Tau/Main.lean), [exact Gaussian identity](formal/Thirteen/Gaussian/Main.lean) |

The qualitative and quantitative statements are proved by different algebraic reductions. The [paths through the exported proof](verification/paths.txt) show exactly where these proofs diverge and which dynamical results they share. Neither `Smale13.outgrows_powers` nor `Smale13.estimates` invokes the other. Theorem 1.1 uses the quantitative construction and imposes all the geometric requirements on the same cycles. Lean uses Fourier squaring, a counting argument and sample sign margins. The exact Gaussian identity is proved separately. In the classical case the formal proof controls finite differences of endpoints, uses two intermediate value arguments, and chooses a small tilt via a critical-value estimate. The manuscript differentiates the endpoint maps and applies a fixed-point theorem. The single-theorem proof certifies Theorem 1.1 by this route. The [guide to the formal proof](FORMAL-PROOF.md) explains this argument and distinguishes the three exports. The [complete statement](formal/ArticleStatement.lean) uses only Mathlib.

## Additional consequences

- Theorem 1.3 gives integer counterexamples to the polynomial form of the real $\tau$-conjecture. Section 4.2 bounds their sizes. The integer-root question is distinct.
- Corollary 1.4 counts all distinct real roots. Reflect, square and subtract a small positive regular value to get at least as many simple positive roots. A planar upper bound would therefore bound the number of real roots.
- Proposition 1.5 gives explicit costs in the classical family. Lemma 6.4 matches sums of powers of positions to shorten a pair of forward words for a Lie bracket. The profile degree still depends on the bit length of the leaf exponents.
- Corollary 1.6 is conditional. A bound $\exp(O((\log d)^{2-\varepsilon}))$ on cycles for the odd-degree family with quadratic even part, for fixed $0<\varepsilon<1$, would exclude polynomial-size complex arithmetic circuits for the permanent. Under the small-circuit hypothesis, the number of cycles in this class would exceed $\exp(\gamma(\log d/\log\log d)^2)$ for some $\gamma>0$ at every sufficiently large exact odd degree $d$. Section 4.3 splits the exponent of each monomial into bits and reduces a hypothetical circuit to depth four before the monomial substitution.

## Boundaries of the answer

Section 1.2 and Appendix A.4 give the sufficient threshold from the written proof. It lies far beyond direct computation. The transfer results, the formula bounds for all large input lengths, the coefficient estimates and the conditional result about circuits are justified in the text. Section 7.8 gives a computable upper bound on the least coefficient height by a theoretical search. We give no growth rate for this bound, no estimates on the spacing or stability margins of the orbits and no upper bound on the total number of limit cycles.
