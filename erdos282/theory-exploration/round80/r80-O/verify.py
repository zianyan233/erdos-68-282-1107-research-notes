# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Independent finite tests for R80-O. Python >= 3.9. No outside imports."""
from functools import lru_cache
from math import gcd

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


@lru_cache(None)
def turn(y, u, v, m):
    """Necessary local 2-adic and Jacobi conditions; y known modulo 24m."""
    if (u - v) % gcd(2*y, 8):
        return False
    n = u*v
    if (3*m)**10 % abs(n):
        return True
    # For 8 | y we have n = 1 mod 8, hence reciprocity gives (y/|n|).
    # Otherwise y's odd part below is exact up to the needed modulus.
    if y % 8:
        a, b = n, y//gcd(y, 8)
    else:
        a, b = y, abs(n)
    sign = 1
    a %= b
    while a:
        while a % 2 == 0:
            if b % 8 in (3, 5):
                sign = -sign
            a //= 2
        if a % 4 == b % 4 == 3:
            sign = -sign
        a, b = b % a, a
    return b == 1 and sign == 1


@lru_cache(None)
def forward(y, v, b, m):
    # If b and b' are units, there is a unit choice iff y b'=b(b+y+v).
    r = b*(b+y+v) % m
    return tuple(c for c in range(1, m) if gcd(c, m)==1 and y*c % m == r)


@lru_cache(None)
def possible(T, d, m):
    """Last-entry, first-exit; close reachable states including all returns."""
    assert T % 3 == d % 3 and d % 3
    assert 0 <= T < 24*m
    lo = d % 3
    hi = d - lo
    if lo > hi:
        return False
    states = {(lo, 3, c) for b in range(1, m) if gcd(b,m)==1
              for c in forward((T+lo-3)%m, 3, b, m)}
    todo = list(states)
    while todo:
        i, u, b = todo.pop()
        y = T+i
        if i == hi and turn(y, u, 3, m) and forward(y%m, 3, b, m):
            return True
        for j in range(i%2+1, min(i+4,d), 2):
            v = j-i
            if (T+j)%3 == 0 or not turn(y, u, v, m):
                continue
            for c in forward(y%m, v, b, m):
                z = j, v, c
                if z not in states:
                    states.add(z)
                    todo.append(z)
    return False


def residues(d,m=5):
    return [T for T in range(d%3,24*m,3) if possible(T,d,m)]


def series(sign, ds, verbose=True):
    pairs = [(M,z) for M in range(1,120,2) for z in range(120)
             if gcd(M,30)==1 and (M+z)%3==1]
    for d in ds:
        pairs=[(M,z) for M,z in pairs
               if possible((M+d*z if sign<0 else M-d*(z+1))%120,d,5)]
        if verbose:
            print("5",d,len(pairs))
    pairs=[(M+i,z+j) for M,z in pairs for i in range(0,840,120)
           for j in range(0,840,120) if (M+i)%7]
    for d in ds:
        pairs=[(M,z) for M,z in pairs
               if possible((M+d*z if sign<0 else M-d*(z+1))%840,d,35)]
        if verbose:
            print("35",d,len(pairs))
    return set(pairs)


if __name__ == "__main__":
    for d in (1,2,4,5,8,11):
        assert not residues(d)
    assert residues(7)==[34,58,94,118]
    assert residues(14)==[50,110]
    print("Gaps: 1,2,4,5,8,11 empty; 7,14 even only")
    minus = series(-1,(7,10,13,16,19))
    assert len(minus)==16
    assert {(M%140,z%140) for M,z in minus} == {(41,139),(121,139)}
    mid = series(-1,(10,13,16,19),False)
    plus = series(1,(17,20,23,26),False)
    assert len(mid)==136 and len(plus)==560
    print("joint orientation counts",len(minus),len(mid),len(plus))
