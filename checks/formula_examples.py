"""Reproduce the numerical illustrations in Sections 1-4 of the manuscript.

Run with Python 3.8 or later. The polynomial checks use exact arithmetic.
The scale comparisons use decimal approximations to logarithms and square roots.
"""

from collections import Counter
from decimal import Decimal as D, localcontext
from fractions import Fraction
from math import comb, factorial, prod


def multiply(a, b):
    """Multiply coefficient lists in increasing order of powers."""
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] += x * y
    return result


def pair_weight(x, y):
    corner, p = x
    other, q = y
    if corner == other:
        return [0]
    if {corner, other} in ({"a", "c"}, {"b", "d"}):
        return [0] * p + [p] if p == q else [0]
    if corner in "bd":
        return pair_weight(y, x)
    # Extract the coefficient of z^(q-1) by the binomial theorem.
    coeff = [(-1)**(q-1-j) * comb(p-1, q-1-j) * comb(p+j, j)
             for j in range(q)]
    B = multiply([p, -p], coeff)
    same_row = (corner in "ab") == (other in "ab")
    return B[::-1] if same_row else [0] * p + B


def matchings(parts):
    """Pair the first occurrence with each remaining occurrence in turn."""
    if not parts:
        yield [1]
        return
    for j in range(1, len(parts)):
        weight = pair_weight(parts[0], parts[j])
        for term in matchings(parts[1:j] + parts[j+1:]):
            yield multiply(weight, term)


def normalization(parts):
    return prod(k**m * factorial(m) for k, m in Counter(parts).items())


def matching_examples():
    for a, b in [((1,), (1,)), ((2, 1), (1, 1))]:
        parts = [(c, k) for c, label in zip("abcd", (a, b, a, b)) for k in label]
        total = [0] * (1 + 2 * (sum(a) + sum(b)))
        for term in matchings(parts):
            for i, value in enumerate(term):
                total[i] += value
        scale = normalization(a) * normalization(b)
        F = [Fraction(v, scale) for v in total]
        assert sum(F) == 1 and F == F[::-1]
        print(f"a=c={a}, b=d={b}")
        print("  F_s =", *F, "  sum =", sum(F), "  absolute sum =", sum(map(abs, F)))


def polynomial_examples():
    for n in range(1, 6):
        degree = 2**n - 1
        coeff = [(-1)**j * 4**(degree**2 - j**2) for j in range(degree + 1)]

        def value(h):
            """Evaluate the cleared polynomial at 2^h by Horner's rule."""
            y = 0
            for c in reversed(coeff):
                y = (y << h) + c
            return y

        # Negative inputs give only positive terms. The leading coefficient
        # is -1, so any rational root divides the constant 4^(degree^2).
        roots = [h for h in range(2 * degree**2 + 1) if value(h) == 0]
        margin = min(Fraction((-1)**j * value(4*j), 4**(degree**2 + j**2))
                     for j in range(degree + 1))
        assert roots == [2 * degree] and margin >= Fraction(1, 2)
        print(f"n={n}, degree={degree}, sole rational root=4^{degree}, "
              f"minimum signed sample={float(margin):.8f}")


def cost_ratio(ell, n):
    """Evaluate the displayed upper bound A_n divided by n log 2."""
    g = 2**(2**ell)
    w = (n + g*g - 1) // (g*g)
    label_bits = w + (g+1) * (1 + 2**ell)
    edges = D(2*g*g)
    weight = edges * D(label_bits + 1)**2
    log_factor = (2*weight + 2).ln()
    cost = D(0)
    for i in range(ell):
        next_vertices = 2**(2**(ell-i-1))
        cost += 3*edges*log_factor/2 + 6*(edges*weight/next_vertices).sqrt()
        edges /= 2
    cost += 3*(edges*weight).sqrt()
    return cost/(D(n)*D(2).ln())


def scales():
    log2 = D(2).ln()
    terms = [(D(2)**(j - 2**(j-1))).sqrt() for j in range(1, 14)]
    print(f"xi_6={sum(terms[:6]):.10f}, tail bound={2*terms[6]:.5E}")
    for ell in (11, 12, 13):
        g = 2**(2**ell)
        ratios = [cost_ratio(ell, n) for n in (g**4, 15*g**4, g**8-1)]
        lower = (6 + 12*sum(terms[:ell])) / (D(2**ell).sqrt()*log2)
        # Compute the small additive correction separately to avoid rounding it away.
        gap = 4*lower*2**ell/g + D(96*2**ell)/(g*g)
        assert all(f"{r:.3f}" == f"{lower:.3f}" for r in ratios)
        print(f"ell={ell}, first n=2^{4*2**ell}, c_ell={lower:.9f}, "
              f"uniform correction bound={gap:.4E}")
        print("  Ratios at g^4, 15g^4, g^8-1 =", *(f"{r:.3f}" for r in ratios))

    # Only log log D(x) is needed. Never form the threshold degree itself.
    for x, k in ((40, 41), (46, 53)):
        loglog = 4**(x+6) * log2 + log2.ln()
        exponent = loglog.sqrt() / 2**k
        print(f"D({x}), c=2^-{k}, exponent={exponent:.9f}")
        if x == 46:
            target = D(36 * 2**106)
            print(f"  Exponent exceeds 6 for log log d > 36*2^106 "
                  f"({target/loglog:.6f} times log log D(46)).")


if __name__ == "__main__":
    polynomial_examples()
    matching_examples()
    with localcontext() as ctx:
        ctx.prec = 50
        scales()
