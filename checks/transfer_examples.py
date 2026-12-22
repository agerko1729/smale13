"""Exact examples for the real-root perturbation and the Boolean sum."""

from fractions import Fraction
from itertools import product
from math import prod


def check_roots():
    # F has five distinct real roots. Choose the reflection F(-x).
    roots = {-3: 3, -1: 2, 0: 1, 2: 2, 4: 1}  # root: multiplicity
    reflected = {-r: m for r, m in roots.items()}
    h = Fraction(1, 16)
    delta = Fraction(1, 10000)

    def shifted_square(x):
        return prod((x - r) ** (2 * m) for r, m in reflected.items()) - delta

    count = 0
    for r, m in reflected.items():
        if r < 0:
            continue
        others = [(s, k) for s, k in reflected.items() if s != r]
        assert all(abs(r - s) > 2 * h for s, k in others)

        # The logarithmic derivative of F(-x)^2 is 2 sum_s m_s/(x-s).
        # For 0 < |x-r| <= h, the r term dominates all others combined.
        assert m / h > sum(k / (abs(r - s) - h) for s, k in others)
        assert shifted_square(r) < 0
        ends = [r + h] if r == 0 else [r - h, r + h]
        for x in ends:
            assert x > 0 and shifted_square(x) > 0
            count += 1  # One simple root strictly between r and x.

    assert count == len(roots)
    print(f"The perturbed example has a simple positive root in each of {count} disjoint open intervals.")


def boolean_sum(n, x):
    """Evaluate Q_n at W_i = (-x)^(2^i) using the Boolean factors."""
    w = [(-x) ** (2**i) for i in range(n)]
    total = Fraction(0)
    for b in product((0, 1), repeat=n):
        term = prod(1 - b[i] + b[i] * w[i] / 4 ** (4**i) for i in range(n))
        for i in range(n):
            for j in range(i + 1, n):
                cross = Fraction(1, 4 ** (2 ** (i + j + 1)))
                term *= 1 + (cross - 1) * b[i] * b[j]
        total += term
    return total


def check_encoding():
    # Both polynomials have degree < 2^n, so 2^n sample points suffice.
    for n in range(1, 6):
        for j in range(2**n):
            x = Fraction(j - 2 ** (n - 1), 3)
            direct = sum((-x) ** a / 4 ** (a * a) for a in range(2**n))
            assert boolean_sum(n, x) == direct
        print(f"n={n}: the Boolean sum and P_n agree at {2**n} rational points.")


if __name__ == "__main__":
    check_roots()
    check_encoding()
