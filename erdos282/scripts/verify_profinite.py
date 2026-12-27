#!/usr/bin/env python3
"""[EXACT COMPUTATION] Finite tests for note 01; Python standard library only."""
from fractions import Fraction as F
from itertools import product
from math import factorial, isqrt, prod


def norm(a, b):
    r = a % b
    return F(min(r, b-r), b)


def digits(x):
    rep = {}
    for v in product(range(x), repeat=4):
        rep.setdefault(sum(i*i for i in v), v)
    assert all(i in rep for i in range(x*x))
    anchor = factorial(x)**4
    for k in range(1, x**8):
        ds = [m*x**i for i in range(4) for m in rep[k//x**(2*i) % (x*x)] if m]
        assert len(ds) <= 16 and sum(d*d for d in ds) == k
        assert all(0 < d <= x**4 and anchor % d == 0 for d in ds)
    return x**8-1


def averages():
    count = 0
    for b in range(1, 81):
        for a in range(b):
            s = F(0)
            for k in range(1, 101):
                s += norm(k*a, b)
                assert 16*s >= k*min(1, k*norm(a, b))
                count += 1
    return count


def finite_law():
    # r_5 is a feasible integer but computing r_5! is neither needed nor attempted.
    r, L, total = {2: 2}, {}, 0
    for j in range(2, 5):
        L[j] = factorial(r[j])**2
        total += L[j]
        r[j+1] = isqrt(j*j*total)+1
        assert j*j*total < r[j+1]**2
    law = []
    for bits in product((0, 1), repeat=3):
        p = prod(F(1 if digit else i-1, i) for i, digit in enumerate(bits, 2))
        value = sum(L[i]*digit for i, digit in enumerate(bits, 2))
        law.append((p, value))
        for j in range(2, 5):
            partial = sum(L[i]*bits[i-2] for i in range(2, j+1))
            q = r[j+1]**2
            assert (value+q//2) % q-q//2 == partial
    assert sum(p for p, _ in law) == 1
    checks = 0
    for j in range(2, 5):
        for n in {r[j]+1, (r[j]+r[j+1]+1)//2, r[j+1]}:
            assert all(L[i] % (n*n) == 0 for i in range(j+1, 5))
            cost = sum(p*norm(v, n*n) for p, v in law)
            assert cost <= F(sum(L[i] for i in range(2, j)), r[j]**2)+F(1, 2*j)
            checks += 1
    return len(law), checks


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('verification requires assertions')
    print('[EXACT COMPUTATION] representations:', sum(map(digits, (2, 3, 4))))
    print('[EXACT COMPUTATION] mean-distance tests:', averages())
    print('[EXACT COMPUTATION] (prefix atoms, cost tests):', finite_law())
