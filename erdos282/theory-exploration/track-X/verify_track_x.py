# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Exact, finite checks for Track X. Run python3 -B verify_track_x.py."""
from fractions import Fraction as Q
from math import isqrt, gcd

if not __debug__:
    raise SystemExit("Assertions must be enabled.")


def flip(t, r):
    return -t + r*t*t - t**3


def identities():
    # Polynomial interpolation grids: see report for the degree bounds.
    for r in range(-5, 6):
        for t in range(-5, 6):
            a = t*t-r*t+2
            b = t*t-(r+1)*t+r+1
            e = t*t-(r-1)*t+1-r
            assert flip(flip(t, r), r)-t == t**3*a*b*e
            assert flip(t, r)-(r-1-t) == (1-t)*e
    # Neutral swap, affine chart 0 <-> 1, with uv=1.
    for u in map(Q, range(-9, 0)):
        v = 1/u
        A, B = u+v+2, -1-u
        assert u*u*(v*(B-A)+(2*A+B)*u*u) == (u+1)**3*(u*u-1)
    for q in map(Q, range(-4, 5)):
        for t in range(-5, 6):
            S = t*t*(t*t+3*q/4)
            N = t*(t*t+q/4)
            assert (t*t+q)*N*N-S*S == q**3*t*t/16
            M = S*(t*t+q/4)
            assert M == (t**3+q*t/2)**2 - q*q*t*t/16
    print("identity grids: flip, swap, quartic gap and nonsquare remainder OK")


def curve():
    def rhs(x):
        return x*(x-1)*(x+15)
    for x in range(-4, 5):
        assert rhs(4*x-3) == 16*(4*(x**3+x*x-5*x+2)+(x+1)**2)
    pts = [(0, 0), (1, 0), (-15, 0), (-3, 12), (-3, -12), (5, 20), (5, -20)]
    assert all(rhs(x) == y*y for x, y in pts)
    counts = {p: 1+sum((y*y-rhs(x)) % p == 0 for x in range(p)
                       for y in range(p)) for p in (7, 11)}
    assert counts == {7: 8, 11: 16}
    sq = {z*z % 16 for z in range(16)}
    residues = {(-m**4+14*m*m*n*n+15*n**4) % 16
                for m in range(16) for n in range(16) if (m | n) & 1}
    assert residues.isdisjoint(sq)
    assert {a*a % 5 for a in range(1, 5)}.isdisjoint(
        {2*a*a % 5 for a in range(1, 5)})
    print("E: affine witnesses =", len(pts), "good reduction =", counts,
          "excluded quartic mod 16 =", sorted(residues))


def toys():
    # Each rationality condition separately survives.
    r = Q(7, 3)
    assert flip(2, r) == Q(-2, 3) and flip(Q(-2, 3), r) == 2
    assert r*r-4 == Q(13, 9)
    r = Q(5, 2)
    assert flip(2, r) == flip(Q(1, 2), r) == 0
    assert (r-1)*(r+3) == Q(33, 4)
    # The first gap alone is consistent; this does not give a telescope.
    for t in range(1, 15):
        S, N = t*t*(t*t+3), t*(t*t+1)
        assert Q(t*t+4, S*S) - Q(1, N*N) == Q(4*t*t, (S*N)**2)
    tested = 0
    for b in range(2, 201):
        for a in range(1, b):
            if gcd(a, b) != 1:
                continue
            w = (b*b+3*a*a)*(5*b*b-a*a)
            assert isqrt(w)**2 != w
            tested += 1
    print("one-sided toys OK; reduced 0<s<1, denominator <=200:", tested, "tested, 0 hits")


def families():
    t, u = 5, 1
    for _ in range(6):
        d = 4*t*t+3
        z = t*d
        b = z*(4*z*z+3)
        g = 2*u*(4*t*t+1)*(4*z*z+1)
        assert t*t-26*u*u == -1 and 2*(b*b+1) == 13*g*g
        roots = [d, 6*z, g, g*b]
        assert all(x < y for x, y in zip(roots, roots[1:]))
        tail = Q(0)
        for n in reversed(roots):
            tail += Q(1, n*n)
            assert Q(1, n*n) <= tail < Q(1, (n-1)**2)
        assert 0 < tail < Q(1, 4)
        for n in roots:
            tail -= Q(1, n*n)
        assert tail == 0
        t, u = 51*t+260*u, 10*t+51*u
    print("note 02: 6 double-Chebyshev words, 24 greedy cuts, 6 exact stops")


if __name__ == "__main__":
    identities()
    curve()
    toys()
    families()
