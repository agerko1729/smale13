"""Check the unmodified words in the example following the forward bracket lemma.

Run with python word_example.py. The initial blocks UB and VB have a
common coefficient w = (4/3 + 4) z^(-3/4) at order one. Their difference
starts with u^2 f, where f = z^(-7/4). These are the only inputs needed.
We can replace VB by z + u w and UB by z + u w + u^2 f.

To see why, write the current minus map as H = Id + b and the plus
map as H + d, with b = u a + O(u^2) and d = u^k c + O(u^(k+1)).
The next plus word applies H + d first, then H. Subtracting the
reverse composition gives the exact difference

    b(H + d) - b(H) - (d(H) - d).

Taylor expansion in z gives u^(k+1) (a' c - c' a) + O(u^(k+2)).
Both new maps have coefficient 2a at order one since k >= 2.
Thus each step needs only a and c. Starting at k = 2 and taking three
steps, the replacement preserves the difference through order five.
All series are analytic near (u,z) = (0,1).

Below we compose the replacement maps directly at z = 1, retaining
coefficients of u^0 through u^5. No Lie brackets are evaluated.
"""

from fractions import Fraction as Q


def power(z, p):
    """Coefficients of z(u)^p by the binomial series, given z(0) = 1."""
    term = [Q(1)] + [Q(0)] * 5
    result = term.copy()
    for k in range(1, 6):
        # Multiply the previous term by (z - 1) * (p - k + 1) / k.
        term = [
            (p - k + 1) / k * sum(z[j] * term[i - j] for j in range(1, i + 1))
            for i in range(6)
        ]
        result = [x + y for x, y in zip(result, term)]
    return result


def apply(word):
    z = [Q(1)] + [Q(0)] * 5
    for block in word:
        w = [Q(16, 3) * x for x in power(z, Q(-3, 4))]
        f = power(z, Q(-7, 4)) if block == "+" else [Q(0)] * 6
        # The leading zeros multiply w by u and f by u^2.
        z = [x + y + t for x, y, t in zip(z, [0] + w, [0, 0] + f)]
    return z


if __name__ == "__main__":
    plus, minus = "+", "-"
    for _ in range(3):
        plus, minus = plus + minus, minus + plus
    delta = [x - y for x, y in zip(apply(plus), apply(minus))]
    if delta != [0] * 5 + [Q(45056, 3)]:
        raise ArithmeticError(delta)
    print(f"P_3^+(1) - P_3^-(1) = ({delta[5]}) u^5 + O(u^6)")
