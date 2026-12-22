"""Check the shorter bracket in a free noncommutative algebra.

Write V=1+v, B=1+b, U=V+f, A=B+g. Assign weights 1, 1, p, s
to v, b, f, g. Discard only terms of weight greater than p+s.
The string 'fg' denotes a different monomial from 'gf'.
"""

from math import comb


def product(length, ones, p, s, modified):
    """Expand the list of UB and VB blocks, optionally replacing the first B."""
    weight = {"v": 1, "b": 1, "f": p, "g": s}
    terms = {"": 1}
    for j in range(length):
        first = "vf" if j in ones else "v"
        second = "bg" if modified and j == 0 else "b"
        for letters in (first, second):
            # Each factor is 1 plus the sum of the indicated letters.
            out = terms.copy()
            for word, coeff in terms.items():
                order = sum(weight[x] for x in word)
                for x in letters:
                    if order + weight[x] <= p + s:
                        out[word + x] = out.get(word + x, 0) + coeff
            terms = out
    return terms


def difference(left, right):
    result = {}
    for word in left.keys() | right.keys():
        coeff = left.get(word, 0) - right.get(word, 0)
        if coeff:
            result[word] = coeff
    return result


def check(s, alpha, gamma):
    length = 1 + max(alpha | gamma)
    assert 0 in alpha and 0 not in gamma
    for i in range(s + 1):
        assert sum(j**i for j in alpha) == sum(j**i for j in gamma)

    for p in (s, s + 1):
        for modified in (False, True):
            left = product(length, alpha, p, s, modified)
            right = product(length, gamma, p, s, modified)
            if p == s:
                assert left["ff"] == right["ff"] == comb(len(alpha), 2)
            expected = {"fg": 1, "gf": -1} if modified else {}
            assert difference(left, right) == expected
        print(f"p={p}, s={s}, {length} blocks: 0 before replacement, fg-gf after")


if __name__ == "__main__":
    check(1, {0, 4}, {1, 3})
    check(2, {0, 4, 5}, {1, 2, 6})
    check(3, {0, 4, 7, 11}, {1, 2, 9, 10})
    check(4, {0, 4, 7, 11, 13, 14, 21, 22}, {1, 2, 9, 10, 12, 16, 19, 23})

    # Negative control. These lists agree for i=0,1 but fail for i=2.
    left = product(5, {0, 4}, 2, 2, False)
    right = product(5, {1, 3}, 2, 2, False)
    assert difference(left, right)["vvf"] == 3
    print("Omitting the second moment leaves the coefficient of vvf equal to 3.")
