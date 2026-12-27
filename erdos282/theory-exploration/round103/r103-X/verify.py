# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


"""Self-check exact constructions in report.md; no terminal-height test."""
from fractions import Fraction as F
from math import gcd, isqrt


def step(H, n):
    assert n - 1 < H < n
    return (1 / (H * H) - F(1, n * n)) ** -1


for t in (3, 5, 7, 9, 11, 13):
    s = t * t - 2
    n = s * (s - 1) * t // 2
    assert 0 < s * s < 2 * n - 1
    w = F(n ** 4, s * s) - n * n
    h, z = (s * s - 1) // 2, s * s - 2
    while True:
        m = h * z // 2
        assert h % 2 == 0 and z % 2 == 1 and 0 < h * h < 2 * m - 1
        assert w == m * m - h * h
        w = F(m ** 4, h * h) - m * m
        z = z * z - 2
        h //= 2
        if h % 2:
            assert w.denominator == 4 and w == F((h * z) ** 2, 4) - h * h
            break


def P(x):
    return F(x * (x + 2), 2 * (x + 1))


def Q(x):
    return F((x + 1) ** 2 + 1, 2 * (x + 1))


def rem(x, y):
    return F(1, x * x) + (1 + 1 / P(x) ** 2) / (y * y)


for x, y in [(5, 7), (12, 43), (72, 235), (954, 9999)]:
    z = P(x) * y * Q(y) / P(y)
    assert rem(x, y) - rem(y, z) == F(1, x * x)
    a = F(x * (x + 2), y + 2)
    b = y * (y + 2) / (z + 2)
    assert a * b == F(2 * (x + 1) * y * (y + 2), (y + 1) ** 2 + 1) * z / (z + 2)


def state(m, d, u):
    a, c = (m * m - 1) // 2, (m * m + 1) // 2
    assert c % d == 0 and gcd(u, d) == 1 and 0 < u < d
    h, n = F(a * u, d), u * c // d
    after = F(n * a, m)
    assert step(h, n) == after * after
    assert after.denominator == m // gcd(m, u)
    return h, n, after


m, d, u = 5, 13, 6
t, q, v = 7, 5, 3
h, n, j = state(m, d, u)
assert (n, j) == (6, F(72, 5))
assert state(t, q, v) == (j, 15, F(360, 7))
assert 2 * d * (t * t - 1) * v == (u // gcd(m, u)) * (m ** 4 - 1)
assert (4 * v * d - u // gcd(m, u)) % q == 0
assert 2 * 360 // (7 * 52 - 360) + 1 == 181
assert isqrt(181) ** 2 != 181
print("R103-X exact identities and failed extensions: OK")

