# A classical Liénard construction with one even term

[IntegerStatement.lean](IntegerStatement.lean) defines the claim
`Thirteen.Classic.OneEven.Count D R`. It requires a monic primitive of
degree `D` with integer coefficients, zero constant and linear terms,
a strictly positive quadratic coefficient and no other even terms.
The orbit, isolation, hyperbolicity and nesting conditions come from the
[independent cycle definitions](../Nest/Statement.lean).

[Main.lean](Main.lean) proves the reduction `realize_two_words`, and
`realize_two_words_explicit` with the sufficient bound
$$
                 D\ \text{odd},\qquad
                 D\ge[101(m+3)(J+1)]^{1016}.
$$
The input consists of two lists of at most $J$ scalar letters of
degree at most $m$, giving opposite strict comparison signs at
successive positive test inlets. The conclusion gives as many
nested hyperbolic cycles as there are intervals between those inlets.
The exponent is deliberately generous. There is no bound on
the coefficient sizes. The reduction consumes the same letters as
[the unrestricted classical construction](../Tuning/Main.lean).

The [written argument](../../../paper/smale13.tex)
uses Chebyshev and Bernstein polynomials. The formal construction
uses explicit polynomial products, estimates on finite chords,
and controlled rounding to obtain integer coefficients. The proof
below explains these differences.

## The upper contacts

Write $t=x^2/2,\ v=x^5$. In [Coordinate.lean](Coordinate.lean)
the two groups of upper contacts occupy disjoint intervals of
$t$, contained in $[5/8,37/40]$. Write $c_i$ for the value
of $v$ at the intended signed contact. Let
$$
 \begin{split}
    r &=2m+6,\qquad p=10^{12}r(2(J+1)+2),\qquad N=p^6,\\
    K_p(u) &=(1-u^2/4096)^{p^2+1},\\
    Q_{c,d}(v) &=\left(1-K_p(v-d)
                            \left(\frac{v-c}{c-d}\right)^2\right)^2,\\
    H_i(v)&=K_p(v-c_i)\prod_d Q_{c_i,d}(v)^r ,\\
    G(v)&=\prod_i(1-H_i(v))^r,\qquad W(v)=G(-v)-G(v).
 \end{split}
$$
Here $d$ ranges over all reflected contacts $-c_j$ and both
values of $v$ at $t=1$. The two groups and the peak are
separated far enough that $|c_i-d|\ge 1/20$. Each $Q$ is
in $[0,1]$ on $[-32,32]$, vanishes at $d$, and is one
at $c$. To see the first assertion, combine
$(v-c)^2\le 2(v-d)^2+2(c-d)^2$ with
$$
                   K_p(u)(1+p^2u^2/4096)\le 1 .
$$
This estimate holds for $|u|\le64$.

Thus $H_i\in[0,1]$, with value one only at $c_i$.
The odd polynomial $W$ has absolute value at most one.
It equals one at the intended signed contacts only and
vanishes at both peaks. At $v=c_i$ the gap $1-W(v)$
vanishes to order at least $r$. In fact $G$ has a
factor $(1-H_i)^r$ there and every $H_j(-v)$ has a
zero of order at least $r$. Also $|W|\le10^{-3}$
for $0\le t\le1/2$, and its derivative in $t$ on
either side is bounded by $N$ for $0\le t\le2$.
See [Bell.lean](Bell.lean), [Shield.lean](Shield.lean),
[Knot.lean](Knot.lean) and [Plate.lean](Plate.lean).

A nonnegative weight $Z_i(v)=H_i(v)\prod_{j\ne i}(1-H_j(v))^r$
on the working interval is positive at $c_i$. For the
$i$-th letter use the odd weight
$(Z_i(v)-Z_i(-v))/Z_i(c_i)$. This is one at its contact,
and all other weights vanish to order $r$ there. The
contribution of the unfavorable sign is controlled everywhere by
$$
             Z_i(-v)\le H_i(-v)\le 1-G(-v)\le 1-W(v).
$$
Thus the negative gap of the background can absorb the small
coefficients of these terms uniformly, even near the contacts.
This estimate is in [Slot.lean](Slot.lean) and [Tail.lean](Tail.lean).
[Texture.lean](Texture.lean) and [Core.lean](Core.lean)
give the local scaled limits. [Acts.lean](Acts.lean)
propagates the upper endpoint through the word.

## The lower depressions

Use two parameters $a,b\in[-1,1]$. Set $s=\pm1$,
$u_+=1/32,\ u_-=2/25$. With the same bell $K_n$ as
above define
$$
 \begin{split}
    d_{s,n}(t)&=(t/u_s)^{5/2} K_n(t-u_s),\\
    h_s&=(7-2sa)/20,\qquad w_s=(1+s\sin(b\pi/2))/2,\\
    b_s(t)&=h_s\left(w_s d_{s,N^{12}}(t)
                     +(1-w_s)d_{s,N}(t)\right),\\
    W_s(t)&=W(s(2t)^{5/2}),\\
    P_s(t)&=(t-1)(1-W_s(t))-
      (1-t)^2(1-W_s(t)^2)(b_s(t)-b_{-s}(t)).
 \end{split}
$$
Then $P_++P_-=2(t-1)$, the derivative at one is one,
and division by $(t-1)(1-W_s)$ leaves a factor
between $1/20$ and two. In particular the upper contacts
and the order of vanishing there are preserved.
[Panel.lean](Panel.lean) proves that the two global minima
have opposite strict order on the faces $a=\pm1$.
The first profile increases and the second decreases
with $a$ on $[0,2]$, with strict increase of the
first throughout $(1,2]$.

The controls are polynomial in $x$ on the two sides
together. Indeed the signed factor $\pm(2t)^{5/2}$
is $x^5$. See [UpperRep.lean](UpperRep.lean),
[LowerRep.lean](LowerRep.lean) and [Degree.lean](Degree.lean)
for the degree estimates.

## Action without differentiating a running minimum

On the face $b=s$ the $s$-side depression uses the
narrow bell. The minimum of $P_s$ on $[t,1]$ rises
by at least $1/10$ between $u_s$ and $u_s+N^{-10}$.
On the opposite side the rise on the *larger* interval
$[u_s-N^{-6},u_s+N^{-6}]$ is at most $N^{-4}$.
Indeed there the narrow bell adds a nonnegative term,
which is at most $N^{-5}$ at the right endpoint.
The slope of the rest is at most $200000N$.
The full opposite slope is bounded by $N^{13}-1$
on this interval and $N^7-1$ outside.

[Crest.lean](Crest.lean) proves that the lower graph
converges at every fixed $t<1$ to the running minimum,
and extends the [finite-chord estimates](../Tuning/README.md)
to this setting. Write $L$ for the lower graph on
the longer excursion and $A' = P'L'$ for the actual
partial action. Up to errors tending to zero, the
estimate identifies the quantity $-\mu$ times the
logarithm of the chord at the axis with the partial
action up to the shorter peak. Its lower bound uses
$$
                   \big(A-\mu\log(P-L)\big)'=(L')^2 .
$$
[Cost.lean](Cost.lean) integrates the square bound
$(L')^2\ge 2cL'-c^2$ on a subinterval. The two
logarithmic errors vanish at the ends. Taking
$c=N^{10}/10$ yields a strict lower bound
$N^{10}/200$ on the $s$ side for small scales.
The opposite upper bound is strictly smaller, from
the three derivative estimates and variation bounds
above. See [Narrow.lean](Narrow.lean) and
[Opposite.lean](Opposite.lean).

[Board.lean](Board.lean) matches the two endpoints and
the two chords exactly by two applications of the
intermediate value theorem. A subsequence of the
chosen parameter pairs converges in the square.
The local distortion estimate, using the common unit
slope, sends each matched inlet to its original value
in the limit.

## Orientation and integer coefficients

The standard negative-ray first-return construction
reflects both coordinates, reversing the sign of the
even coefficients. [Reflect.lean](Reflect.lean)
first changes the matched lower ordinate into a
matched upper ordinate by inverting two monotone
functions. The strict sign comparisons survive on the
overlap of their ranges. Reflecting both coordinates
now restores the desired sign. [Integer.lean](Integer.lean)
uses [integer rounding and dilation](../Integral/Main.lean)
to retain the zero coefficients and the positive
quadratic term. The extra adjustable powers are a
cubic for the nondegenerate returns and the odd
leading power for the monic normalization.

The external input for this reduction is the two-word
construction. The reduction alone gives no separate
result for a primitive consisting entirely of odd powers.
