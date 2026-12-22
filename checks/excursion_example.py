"""Evaluate the example in Figure 6 and Section 7.4 with Python 3.

The two integrals of squared derivatives use exact rational arithmetic.
The remaining checks use fourth-order Runge-Kutta integration. They
illustrate (7.17) and (7.20) at six values of mu.

Use u = P(T) - w as independent variable on the lower branch w = L(t,T).
The equation for t(u) is regular at u = 0. Varying T at fixed w gives
Y = dt/dT and Y(0) = 1 because dt/dw = 0 at the turn. Also
dY/du = -P'(t) Y/mu, so Y = exp(-A/mu) for A = integral P'(t(u)) du.
At the axis, implicit differentiation gives -L_T = mu Y/(P(0)-L).

The state B integrates P''(t(u)) Y du, which at the axis equals
-integral P''(t) L_T(t,T) dt from 0 to T. This gives a second check.
Use (7.20) to compute mu d_T log(-L_T) + P'(T)^2 and compare it
with a central difference. The step-size check estimates numerical
agreement. It gives no rigorous error bound.
"""
from fractions import Fraction as Q
from math import exp, log


def profile(t):
    return (t - 1) * (t - 1 / 6)**2


def slope(t):
    return (t - 1 / 6) * (3 * t - 13 / 6)


def square_integral(a):
    """Integrate P'(t)^2 between rational a and 1."""
    coeff = [Q(13, 36), Q(-8, 3), Q(3)]
    return sum(x * y * (1 - a**(i + j + 1)) / (i + j + 1)
               for i, x in enumerate(coeff) for j, y in enumerate(coeff))


def solve(mu, T=1., resolution=256):
    h = min(mu, .005) / resolution
    w0 = profile(T)

    def rhs(u, state):
        t, A, Y, B = state
        dp = slope(t)
        return (w0 - u - profile(t)) / mu, dp, -dp * Y / mu, (6 * t - 8 / 3) * Y

    def step(u, state, h):
        def advance(deriv, time):
            return tuple(z + time * val for z, val in zip(state, deriv))

        k1 = rhs(u, state)
        k2 = rhs(u + h / 2, advance(k1, h / 2))
        k3 = rhs(u + h / 2, advance(k2, h / 2))
        k4 = rhs(u + h, advance(k3, h))
        weighted = [a + 2 * b + 2 * c + d for a, b, c, d in zip(k1, k2, k3, k4)]
        return advance(weighted, h / 6)

    state = T, 0., 1., 0.
    for i in range(int(1 / h)):
        u = i * h
        new = step(u, state, h)
        if new[0] <= 0:
            break
        state = new
    else:
        raise ArithmeticError("No crossing in the search interval")

    # Locate t = 0 in the last step.
    a, b = 0., h
    for _ in range(48):
        c = (a + b) / 2
        if step(u, state, c)[0] > 0:
            a = c
        else:
            b = c
    _, A, Y, B = step(u, state, b)
    L = w0 - (u + b)
    gap = profile(0) - L
    negLT = mu * Y / gap
    rel_error = Y / exp(-A / mu) - 1
    scaled_log = A + mu * log(gap / mu)
    residual = -negLT * (slope(0) + mu / gap) - B
    return L, negLT, rel_error, scaled_log, residual


def main():
    cut = Q(13, 18)
    action = square_integral(cut)
    full = square_integral(Q(0))
    assert action == Q(11875, 314928) and full == Q(389, 6480)
    print(f"Integral of q'^2 = {action} = {float(action):.9f}")
    print(f"Integral of p'^2 = {full} = {float(full):.9f}")
    print("     mu         L(0,1)      -L_T(0,1)  relative error   -mu log(-L_T)   derivative residual")
    for mu in (.02, .01, .005, .0025, .00125, .001):
        fine = solve(mu, resolution=512)
        L, negLT, rel_error, scaled_log, residual = fine
        coarse = solve(mu)
        delta = 1e-5
        diff = (solve(mu, 1 - delta)[3] - solve(mu, 1 + delta)[3]) / (2 * delta)
        assert max(abs(x - y) for x, y in zip(coarse, fine)) < 1e-9
        assert abs(coarse[1] / negLT - 1) < 1e-9
        assert abs(rel_error) < 5e-12 and abs(residual - diff - slope(1)**2) < 1e-8
        print(f"{mu:7.5f}   {L:12.8f}   {negLT:12.5e}   {rel_error:13.2e}"
              f"   {scaled_log:13.8f}   {residual:14.8f}")


if __name__ == "__main__":
    main()
