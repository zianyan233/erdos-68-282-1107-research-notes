# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


from fractions import Fraction as F
from math import isqrt


def telescope(a, b, c):
    v = [a, b]
    for _ in range(12):
        v.append(v[-1] * (1 + v[-2]))
    q = [1 + x for x in v]
    for i in range(1, len(v)-2):
        L2 = q[i-1] * q[i]
        assert c / v[i+1] - c / v[i+2] == c / L2
        assert q[i+1] == 1 + L2 - q[i-1]
        assert q[i+2] == 1 + (q[i]-1) * L2
        assert q[i] * q[i+2] == L2 * (q[i]-F(1, 2))**2 + q[i] - L2 / 4
    return len(v)-3


def actual(x):
    v = [1/x]
    roots = []
    for _ in range(10):
        n = 1 + isqrt((x.denominator-1) // x.numerator)
        x -= F(1, n*n)
        if not x:
            break
        roots.append(n)
        v.append(1/x)
    q = [v[i+2] / v[i+1] for i in range(len(v)-2)]
    c = [(z-1) / v[i] for i, z in enumerate(q)]
    for i in range(1, len(q)-1):
        n2 = roots[i+1]**2
        assert n2 == q[i-1] * q[i] / c[i]
        assert q[i+1] == 1 + c[i+1] * n2 - c[i+1] * q[i-1] / c[i]
    return max(0, len(q)-2)


if __name__ == '__main__':
    k = sum(telescope(F(i, 5), F(j, 3), F(2, 7)) for i in range(1, 9) for j in range(1, 8))
    t = sum(actual(F(1, d)) for d in range(25, 60))
    print("telescope", k, "moving", t)

