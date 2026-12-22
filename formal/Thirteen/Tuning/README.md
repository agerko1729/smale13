# Closing two scalar words in the classical Liénard class

[Stage.lean](Stage.lean) specifies a positive scalar passage and a
list of such passages. [Main.lean](Main.lean) uses the polynomial
construction in [Factory](../Factory/) to turn alternating signs of
the difference of the two lists at positive inlets into
[paired excursions](../Classic/Basic.lean). It works at every odd
degree $D\ge100(m+3)(J+1)$, for stage degrees at most $m$
and at most $J$ stages on each side. The subsequent normalization
and count of isolated periodic orbit images are in
[Classic](../Classic/).

The [written reduction](../../../paper/smale13.tex) compares
derivatives with respect to the peak parameter and retains
hyperbolicity at simple matches. The formal argument here uses
finite chords and requires only signs. It avoids differentiated
dependence on the peak and any fixed-point theorem in the
two-parameter tuning.

## The finite chord estimate

Let $P$ be the normalized profile as a function of $t=x^2/2$.
Write $L,N$ for the lower graphs through peaks $S<T$
respectively. On $0\le t<S$, put $D=L-N,\ R=P-N$.
Both are positive and $D'\ge0$. Let the partial action
be $A(t)=\int_0^t P' N'$. Direct differentiation gives
$$
   \big[\mu\log D+\mu\log R-A\big]'
                       = \frac{\mu}{R}D' .
$$
Suppose the peaks lie on a regular increasing leg and
are separated by much more than $\mu$. Elementary
barriers give $\mu/R\le K$ up to $S$ and
$D(S)=R(S)=O(\mu)$. Integrating bounds the change
of the expression in brackets by $O(\mu)$.
With the lower gap at the axis bounded positively, this gives
$$
               \mu\log (L(0)-N(0))
                         =-A(S)+O(\mu(1+|\log\mu|)).
$$
It is enough to use the same longer excursion $N$ for all
comparisons. The smaller peak varies as $S=b+\rho s$, where
$\rho=h^{2m+4}$, $\mu=h^{4m+7}$, and $h\to0^+$.
The error above is $o(\rho)$.

The limiting profile has its minimum at one, increases to the
peak at $b>1$, and has derivative one there. The lower graph
approaches the running minimum uniformly. Hence the partial
action tends to the integral of the squared limiting derivative
from one to $b$. On the much smaller scale between two
smaller peaks $S_a<S_x<T$, the change of the partial
action divided by $\rho$ tends to $x-a$. This follows
by Cauchy's mean value theorem and $R(S_a),R(S_x)=O(\mu)$.
Consequently
$$
    \frac{\mu}{\rho}\log
       \frac{L_x(0)-N(0)}{L_a(0)-N(0)}
                       \longrightarrow a-x .
$$

The construction provides a tilt controlling the minimum and
a second tilt controlling the action. The difference between
lower endpoints is strictly monotone in the first tilt.
Its zero set can therefore be followed as a continuous graph.
The second intermediate value theorem, along that graph,
gives equality of the two finite chords. Both lower endpoints
now match at the ends of the height band. The last limit
shows that matching the lower endpoints at an interior height
changes that height by $o(1)$. This is sufficient to use the
upper passage approximation at the corresponding moving inlets.

## Module guide

| Files | Purpose |
|---|---|
| Order, Strict, Bounds, Depend | Scalar comparison, quantitative gap bounds and continuity of both axis endpoints |
| Chord | Exact differential identity and the finite chord bound |
| Model, Paths, Factory | Parameter scales, limiting profile hypotheses and interface for the constructed polynomials |
| Tracking, Precision, Action, Ratio | The two lower logarithmic limits |
| Rectangle, Endpoints, Calibration | Exact equality at two reference heights |
| Mate, Pairing, Main | Convergence of the matching label and transfer of strict signs |

The formal theorem does not quantify the coefficient precision,
the derivatives of the returns or the hyperbolicity margins.
