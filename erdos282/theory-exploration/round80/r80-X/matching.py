# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Prime-layer and simultaneous recovery checks, independent of audit.py."""
from fractions import Fraction as F
from math import gcd, lcm, prod
from random import Random


if not __debug__:
    raise RuntimeError("requires assertions")


def factors(x):
    assert x > 0
    ans, p = {}, 2
    while p*p <= x:
        while x % p == 0:
            ans[p] = ans.get(p, 0) + 1
            x //= p
        p = 3 if p == 2 else p+2
    if x != 1:
        ans[x] = ans.get(x, 0) + 1
    return ans


def squarepart(x):
    return prod(p**(v//2) for p, v in factors(x.denominator).items())


def value(n):
    return F(1, n*n)


def one(roots, tail, scale):
    b = squarepart(tail)
    a, c = tail.numerator, tail.denominator // b**2
    assert a > 0 and 4*b % scale == 0
    start = tail + sum(map(value, roots))
    t = squarepart(start)
    L = lcm(b, *roots)
    h = L // b
    early = prod(roots[:-3])
    A, rem = divmod(t * prod(roots), b*h*h)
    assert rem == 0
    C = a*h*h + c*sum((L//n)**2 for n in roots)
    assert F(C, c*L**2) == start and L % t == 0
    assert C % (L//t) == 0
    labels = roots[-3:]
    E = [L//n for n in labels]
    alpha, gamma = [1]*3, [1]*3  # gamma[i] is edge opposite i
    budget = 1
    for p, power in factors(L).items():
        for j in range(1, power+1):
            v = p**j
            marks = [i for i, n in enumerate(labels) if n % v == 0]
            other = sum(n % v == 0 for n in [t, *roots[:-3]])
            cost = 1 if b % v == 0 else 2
            surplus = len(marks) + other - cost
            assert surplus >= 0
            budget *= p**surplus
            if other or surplus:
                continue
            if cost == 1 and scale % v == 0:
                alpha[marks[0]] *= p
            if cost == 2:
                gamma[3-sum(marks)] *= p
    assert A == budget
    assert (4*t*early*A*prod(alpha)*prod(gamma)) % (scale*h) == 0
    assert all(gcd(x, y) == 1 for i, x in enumerate(alpha+gamma)
               for y in (alpha+gamma)[:i])
    for i in range(3):
        j, k = (i+1) % 3, (i+2) % 3
        x, y = alpha[i], gamma[i]
        assert scale % x == h % y == 0
        short = (scale//x)*(4*b//scale)*(h//y)
        assert short == 4*(L//(x*y))
        assert E[i] % y == E[j] % x == E[k] % x == 0
        q, r, s = E[i]//y, E[j]//x, E[k]//x
        assert all((short//4) % f == 0 for f in (q, r, s))
        assert (a*(h//y)**2 + c*q*q) % x == 0
        assert (r*r+s*s) % y == 0
    return (any(x>1 for x in alpha), any(y>1 for y in gamma),
            any(x>1 and y>1 for x, y in zip(alpha, gamma)))


def test():
    rng = Random(28280)
    counts = [0, 0, 0]
    rows = 0
    for i in range(6000):
        # Congruences are purely local and require no greedy test.
        if i < 100:
            n = 3+2*i
            roots = (n, 5, 35)
            if n in (5, 35):
                continue
        else:
            roots = tuple(sorted(rng.sample(range(3, 65), rng.randint(3, 7))))
        if i % 3 or i < 100:
            tail = F(1, 2) - sum(map(value, roots))
        else:
            tail = F(rng.randint(1, 60), rng.randint(2, 40)*rng.randint(2, 50)**2)
        assert tail > 0
        b = squarepart(tail)
        for scale in {b, 4*b, gcd(b, rng.randint(1, 50))}:
            flags = one(roots, tail, scale)
            rows += 1
            for j, val in enumerate(flags):
                counts[j] += val
    assert all(counts)
    print("prime-layer boxes; nontrivial alpha, gamma, simultaneous", rows, counts)


def exponents():
    B = F(3, 2)
    bounds = []
    for k in range(3, 101):
        z = B**(k-2)
        A = F(7, 15)*(B**k-1) + F(1, 3)*(B**(k-3)-1)
        assert A == F(229, 180)*z-F(4, 5)
        bound = 2 - F(23, 17)/z
        assert A > F(4, 5) and 2*A/(1+A) <= bound
        assert max(F(5, 6), 2-2/z) <= bound
        assert (2*(z-1)+F(11, 17))/z == bound
        if k <= 5:
            bounds.append(str(bound))
    print("first three powers", bounds)


if __name__ == "__main__":
    test()
    exponents()
    print("PASS: finite identities only")

