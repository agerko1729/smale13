# Research sources and their roles

[Smale's list, second version, Problem 13, pages 15–16](https://www.fim.uni-passau.de/fileadmin/dokumente/fakultaeten/fim/lehrstuhl/muller/SmaleProblems1998.pdf#page=15)
gives the degree as the maximum of the two total degrees. In the special case the degree of the monic primitive is odd and its constant term vanishes. There is no parity restriction on the lower terms. The [two question statements](../formal/Thirteen/Questions.lean) preserve that convention.

The [version record](preprints.json) gives the exact retrieval URLs, sizes and SHA-256 hashes of eight documents cited from Hexagon, Lemmata and the OpenAI repository. The [article source](../paper/smale13.tex) includes seven of these records alongside the bibliography entries. The eighth identifies the OpenAI preprint on the exponential time hypothesis used in the separate [formal argument](../FORMAL-PROOF.md). The records identify all eight documents without redistributing them.

## Review of the agerko1729 repositories

The [manifest](manifest.json) lists the seven public repositories examined, the commits and the SHA-256 hashes of the README files used in the survey. Of these repositories, the proof imports source code directly only from **hilbert-16-sextic**. An import is different from borrowing a method or comparing problem statements. The distinctions are important because the finiteness results here have different quantifiers.

| Pinned repository | What it contributed |
|---|---|
| [hilbert-16-sextic](https://github.com/agerko1729/hilbert-16-sextic/tree/18650d019705695280f5e73edd4829f3880f2acf) | The starting point was a sixth-power lower bound. Scalar passages, reduction to ODE returns, nondegeneracy, nesting and control of the field degree informed the construction. The project uses 53 unchanged source modules on flows, sections, orbits, analytic continuation, nesting and degree. It also adapts the strict rebuild and replay procedure and the orientation criterion from `GapArc.lean`. The sixth-power lower bound itself is unnecessary. |
| [hilbert-16-examples](https://github.com/agerko1729/hilbert-16-examples/tree/cf9043577316e993ccf4959e29af4602b504a9af) | Guided the use of individual trajectory certificates, crossing intervals, separation of cycles and signs of multipliers. |
| [hilbert-16-quadratic](https://github.com/agerko1729/hilbert-16-quadratic/tree/4da70e1a4394615e89a6352cc7b7367fae307569) | Reviewed for bounds and the classification of nests at a fixed degree. These do not constrain the growth exponent when degree varies. The present lower bounds use just one nest. |
| [hilbert-16-uniform](https://github.com/agerko1729/hilbert-16-uniform/tree/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2) | Supplies the degree-by-degree finiteness comparison and a model for replaying declarations. Its finiteness statement gives no growth rate. The argument here counts finite selections of orbits directly. |
| [dulac-finiteness](https://github.com/agerko1729/dulac-finiteness/tree/ee7e4436647001309c77e6c2b99fa5a13893dc97) | Clarifies finiteness for a single field. The construction uses only regular returns and proves isolation locally. It does not need a bound near a singular polycycle. |
| [o-minimality](https://github.com/agerko1729/o-minimality/tree/222ed5bd4a13b45f0dd0a6e81e2a80a47bfc39b8) | Reviewed for control of zeros of transition maps and dependence on definable complexity. A polynomial estimate with other complexity parameters fixed does not supply a universal exponent when those parameters grow with the formula and the degree. No definability or format estimate is assumed. |
| [zilber-pink](https://github.com/agerko1729/zilber-pink/tree/4c80e625ff6531b1beca1e5d81bbf617806ed18b) | Surveyed for possible projection and dimension arguments. No result on Hodge structures or conditional theorem was needed or imported. |

Some of the 53 sextic modules in turn carry code from earlier work. Files in `Sextic/Orbit` and the flow and continuation modules credit Gerko's `hilbert-16-uniform`. The files in `Sextic/Nesting` and `Sextic/Crossing.lean` credit his `TwoNests` project. Their source comments have been kept. The [supplement to the sextic preprint](https://hexagonmath.org/2612.02962v1) describes those earlier sources. The proof here neither assumes a quadratic nest bound nor uses a theorem on uniform finiteness.

The [vendor script](../formal/vendor.py) checks the pinned sextic commit and the bytes of each required file. Its [license](../formal/LICENSE-Sextic) accompanies the supplied code.

## Additional algebraic ideas

The same two pages of Smale's article describe McMullen's use of scalar Lie brackets for Pugh's equation with freely varying functions of time. To prove the assertion for autonomous polynomial fields, we also need to control the degree required to realize a specified sequence of motions. Section 5 gives this count.

- [Claude, *A 2^o(n) Time Algorithm for 3-SAT*, Appendices A and B](https://hexagonmath.org/pdf/2610.00577#page=30) motivated the grid and partition reduction. In the manuscript the construction uses a matching on the parts in four partitions. It gives two complementary costs when the labels have different weights. The identities of Section 3 are proved in the text and in Lean.
- [OpenAI, *The Exponential Time Hypothesis is False*, Sections 2–4](https://github.com/openai/math/blob/42907c9e999cc00d6abe7a50bfc1023250edd1b9/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/paper.pdf) motivated the separate proof by coordinate exchanges and interpolation. The proof works with scalar weights and maintains control of the **tree** size even if there is no sharing of intermediate answers.
- [Koiran](https://arxiv.org/abs/1004.4960), [Koiran, Portier and Tavenas](https://arxiv.org/abs/1205.1015) and [Hrubeš](https://users.math.cas.cz/~hrubes/PDFs/RealTau.pdf#page=1) describe the real-root conjecture for sums of products of sparse polynomials. The counterexample concerns distinct positive real roots with unrestricted coefficient size. It gives no disproof of the integer-root conjecture for constant-free circuits.

See the [article](../paper/smale13.pdf) for the full bibliography and further attributions. In particular, Section 2 traces the scalar example to Hardy, Petrovitch and García-Marco, Koiran and Tavenas. Section 3 identifies the Meixner orthogonality relation. Section 7 relates the limiting integrals to the slow divergence calculations of Dumortier, Panazzolo and Roussarie, and De Maesschalck and Huzak.

The proof imports neither the algorithmic conclusions nor proof code from the two algorithm papers. The mathematical steps used here are proved directly. This survey makes no claim of priority.

## Libraries and licenses

[Lean 4.35.0](https://github.com/leanprover/lean4/tree/v4.35.0) and the [pinned Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) are used throughout. The [Lake manifest](../lake-manifest.json) specifies every repository and revision. The [licenses directory](../licenses/) contains the distributed notices from Lean and all nine pinned packages. The exports contain mathematical declarations from the imported libraries. Library source authors are identified in the original source modules. The verification records identify the [3,636 compiled library modules](../verification/upstream.json) by name and digest.

The export format and external checking tools come with the Lean toolchain. See [Lean4Lean](https://arxiv.org/abs/2403.14064), [con-ron](https://github.com/leanprover/con-ron) and the [Lean source repository](https://github.com/leanprover/lean4). The checker logs record local runs, including executable hashes.
