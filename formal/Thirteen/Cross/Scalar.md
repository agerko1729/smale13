# The scalar orthogonality calculation

These files prove equation (3.4) of the
[partition argument](../../../paper/smale13.tex)
using finite polynomial algebra.

* [Values.lean](Values.lean) defines $R_{kq}$ for $k,q>0$
  by extracting the $z^{q-1}$ coefficient with
  $(1-tz)^{-1}$ replaced by a geometric sum through
  degree $q-1$. When either index is zero the value
  is zero. The polynomial has degree at most $q$
  in $t$ and vanishes at $t=1$.
* [Jets.lean](Jets.lean) proves that extending the geometric
  sum has no effect on the requested coefficient. The
  construction commutes with mapping the coefficient
  ring by a ring homomorphism.
* [Generating.lean](Generating.lean) proves the bivariate
  identity in any commutative ring with $t^{D+1}=0$.
  All sums are finite. If $K(1-tz)=L(1-tw)=1$, put
  $v=(1-z)(1-w)KL,\ a=(1-t)KL$. Then
  $1-tv=(1-tzw)a$. The polynomial
  $H_D(u)=\sum_{k<D}(k+1)u^k$ satisfies
  $$
            (1-u)^2H_D(u)=1-\big(D+1-Du\big)u^D.
  $$
  Nilpotence cancels the correction after multiplying
  by $t$ at $u=tv,tzw$. A finite inverse to
  $(1-tzw)^2$ gives $a^2tH_D(tv)=tH_D(tzw)$.
* [Bivariate.lean](Bivariate.lean) performs the calculation
  in an iterated single-variable polynomial ring and
  extracts the two required coefficients. The inverses
  $K,L$ are finite geometric sums.
* [Kernel.lean](Kernel.lean) applies this argument modulo
  $t^{D+1}$ in $\mathbb R[t]$ and obtains
  $$
    t^{D+1}\ \Bigm|\ q\,t^q[q=r]-
        \sum_{k=1}^D \frac{t^k}{k} R_{kq}(t)R_{kr}(t).
  $$
  This is $\texttt{Thirteen.Cross.R_orth}$. The statement
  allows $D=0$, zero indices and indices greater than
  the truncation order.

Thus the calculation needs no analytic power-series
convergence and no nonvanishing hypothesis on $1-t$
as a real parameter. The matching argument uses the
divisibility conclusion at a finite order.
