# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""[EXACT COMPUTATION] (a) Finite checks for report.md. Run with python3 -B."""
from bisect import bisect_left, bisect_right
from collections import Counter
from fractions import Fraction as Fr
from itertools import product
from math import gcd, prod

if not __debug__:
    raise RuntimeError("assertions required")

A = (8, 11, 16, 13, 16, 11, 8, 13)
PS = (2, 11, 13)
P = 1024 * 121 * 169
DEPTH = 4


def mods(n):
    return (4 * 1024**n, 121**n, 169**n)


def val(x, p):
    assert x
    t = 0
    while x % p == 0:
        x //= p
        t += 1
    return t


def rows(p):
    cap = p**(DEPTH * sum(val(a, p) for a in A) + 6)
    ops = []
    for i, a in enumerate(A):
        d = p**val(a, p)
        ops.append((A[(i+1) % 8], d, pow(a//d, -1, cap)))
    return cap, ops * DEPTH


OPS = {p: rows(p) for p in PS}


def forward(x, p, stop):
    cap, ops = OPS[p]
    for c, d, inv in ops[:stop]:
        assert x % p and (x + c) % d == 0
        x = (x * ((x+c)//d) * inv) % cap
    return x


def odd_table(p, i):
    # [EXACT COMPUTATION] (a) Test through the first p-division.
    out = []
    critical = []
    for z in range(1, p):
        x, k, simple = z, i, True
        while True:
            a, c = A[k % 8], A[(k+1) % 8]
            simple &= (2*x+c) % p != 0
            if a == p:
                if (x+c) % p == 0:
                    (out if simple else critical).append(z)
                break
            x = x*(x+c)*pow(a, -1, p) % p
            k += 1
    if critical:
        assert (p, i % 8, critical) == (11, 6, [10])
        for z in range(10, 121, 11):
            x = z
            for k in (6, 7, 0, 1):
                a, c = A[k], A[(k+1) % 8]
                if a == 11:
                    assert (x+c) % 11 == 0
                    x = x*((x+c)//11)
                else:
                    x = x*(x+c)*pow(a, -1, 121) % 121
            assert x % 11 == 7
    return tuple(out)


def local(p):
    if p == 2:
        S, m, i = [13], 16, 1
    else:
        S, m, i = [0], 1, 0
    levels = {}
    for n in range(1, DEPTH+1):
        end = 8*n - {2: 1, 11: 2, 13: 0}[p]
        while i < end:
            if p == 2:
                a, b, c = A[i % 8], A[(i+1) % 8], A[(i+2) % 8]
                q, offset, step = b//2, 1, 2
                roots = tuple(z for z in range(1, b, 2)
                              if (z*(z+b)*pow(a, -1, 2*b)+c) % (2*b) == b)
                assert roots == ((7, 9) if b == 16 else (1, 7))
                length = 2
            else:
                q, offset, step = p, 0, 1
                roots = odd_table(p, i)
                length = 1
                while A[(i+length-1) % 8] != p:
                    length += 1
            new = []
            for x in S:
                y = forward(x, p, i)
                delta = forward(x+m, p, i) - y
                assert (y-offset) % step == delta % step == 0
                inv = pow(delta//step, -1, q)
                for r in roots:
                    t = ((r-y)//step * inv) % q
                    new.append(x + m*t)
            S, m, i = new, m*q, i+length
        assert i == end and m == mods(n)[PS.index(p)]
        h = {2: 16**n//2, 11: 8**n//2, 13: 4**n}[p]
        assert len(S) == len(set(S)) == h and min(S) >= 0 and max(S) < m
        levels[n] = set(S)
        if n > 1:
            prev = mods(n-1)[PS.index(p)]
            hist = Counter(x % prev for x in S)
            assert hist.keys() == levels[n-1]
            assert set(hist.values()) == {h//len(levels[n-1])}
    for j in range(1, DEPTH):
        q = mods(DEPTH-j)[PS.index(p)]
        hist = Counter(forward(x, p, 8*j) % q for x in S)
        assert hist.keys() == levels[DEPTH-j]
        assert set(hist.values()) == {{2: 16, 11: 8, 13: 4}[p]**j}
    return levels


def chord_table():
    for p, starts, expected in ((11, (2, 6), [0, 2, 6]), (13, (0, 4), [0, 4])):
        places = []
        for start in starts:
            R = odd_table(p, start)
            for i in range(start, start+4):
                a, c = A[i % 8], A[(i+1) % 8]
                pairs = [(x,y) for x,y in product(R, repeat=2) if (x+y+c) % p == 0]
                assert all(x != y for x,y in pairs)
                if pairs:
                    places.append(i % 8)
                if a != p:
                    R = sorted({x*(x+c)*pow(a, -1, p) % p for x in R})
        assert sorted(places) == expected
        print("chord phases", p, sorted(places))


def replay(b):
    V = [b]
    for i in range(16):
        a, c = A[i % 8], A[(i+1) % 8]
        assert gcd(b, 2*a) == 1 and (b+c) % (2*a) == a
        b *= (b+c)//a
        assert gcd(b, 2*c) == 1
        V.append(b)
    result = []
    for p in PS:
        v = val(V[8]-V[0], p)
        for k in range(8):
            chord = val(V[k]+V[8+k]+A[(k+1) % 8], p)
            v += chord-val(A[k], p)
            assert v == val(V[9+k]-V[1+k], p)
        result.append(v)
    assert result == [5, 0, 0]
    print("return bits", [x.bit_length() for x in V[::8]], "final valuations", result)


def perturb(E):
    # [EXACT COMPUTATION] (a) A small two-point analogue, not an infinite code.
    from math import isqrt
    for i in range(1001):
        r = isqrt(i)
        r += r*r < i
        assert i <= r*r < (r+1)**2 < i+(i+10)
    b = 24292165005
    f = b
    for k,a in enumerate(A):
        f = f*((f+A[(k+1) % 8])//a)
    assert (f-b) % (b*b) == 0
    m = mods(4)
    L = prod(m)
    z = 0
    for a,p in enumerate(PS):
        m1,m3 = mods(1)[a],mods(3)[a]
        x = min(x for x in E[p][3] if (x-f) % m1 == 0)
        y = next(y for y in range(x,m[a],m3) if y not in E[p][4])
        z += (L//m[a])*pow(L//m[a], -1, m[a])*y
    t = ((z-f)*pow(b*b, -1, L)) % L or L
    g = f+t*b*b
    assert f < g <= f+L*b*b and (g-b) % (b*b) == 0
    assert (g-f) % (4*P) == 0 and (g-f)*b < f
    for a,p in enumerate(PS):
        assert g % mods(3)[a] in E[p][3] and g % m[a] not in E[p][4]
    print("marker checks 1001; perturbed step multiplier", t)


def shells(E):
    # [EXACT COMPUTATION] (a) Every combination of first-failure levels.
    n, u = DEPTH, 1
    rates = (Fr(1,64), Fr(8,121), Fr(4,169))
    profiles = []
    for a, p in enumerate(PS):
        V = []
        for k in range(u, n+1):
            x = min(E[p][k])
            if k < n:
                x = next(z for z in range(x, mods(k+1)[a], mods(k)[a])
                         if z not in E[p][k+1])
            f = [rates[a]**(n-j) * (x % mods(j)[a] in E[p][j]) for j in range(u,n+1)]
            d = [b-a0 for a0,b in zip(f, f[1:])]
            assert sum(t < 0 for t in d) == (k < n)
            V.append((d, f[-1]-f[0]))
        profiles.append(V)
    for triple in product(*profiles):
        total = sum(prod(t) for t in product(*(z[0] for z in triple)))
        assert total == prod(z[1] for z in triple)
    print("shell profiles", prod(map(len, profiles)))


def certificate(E):
    n = 40
    # [EXACT COMPUTATION] (a) kappa = log(2)/2.
    Y = 2**(n//2)
    X, Q = Y-16, 4*P**n
    B = Q//(8*X**2)
    t = 1
    while 121**t < Y**3 * 8**t:
        t += 1
    u = n-t
    assert u >= DEPTH and B > 1
    M = mods(DEPTH)
    L = prod(M)
    def terms(a):
        m = M[a]
        v = L//m * pow(L//m, -1, m)
        return [x*v % L for x in E[PS[a]][DEPTH]]
    U, V, Z = map(terms, range(3))
    T = sorted((v+z) % L for v in V for z in Z)
    assert len(U)*len(T) == 512**DEPTH//4
    # [EXACT COMPUTATION] (a) Signed representatives and two-sided shells.
    low, high = L, L
    centers = [(-x) % L for x in U]
    for c in centers:
        k = bisect_left(T, c)
        low = min(low, (T[k % len(T)]-c) % L)
        high = min(high, (c-T[k-1]) % L)
    nearest = min(low,high)
    assert (low, high) == (11928032086596799197, 23224642133449246323)
    assert nearest > 2*Y
    def hits(r):
        assert 2*r < L
        count = 0
        for c in centers:
            a,b = c-r,c+r
            count += bisect_right(T,b)-bisect_left(T,a)
            if a < 0:
                count += len(T)-bisect_left(T,a+L)
            if b >= L:
                count += bisect_right(T,b-L)
        return count
    h = len(U)*len(T)
    r, prev, invsum, counts = nearest, 0, Fr(0), []
    while r*100 < L//2:
        nxt = hits(100*r)
        assert prev <= nxt <= h
        counts.append(nxt)
        invsum += Fr(nxt-prev, r*r)
        r, prev = r*100, nxt
    invsum += Fr(h-prev, r*r) + Fr(16*h,L*L)
    bound = Fr(Q,B)**2 * invsum
    assert counts == [64, 5272, 533477, 53305686, 5329279575]
    assert Fr(35087, 10**15) < bound <= Fr(35088, 10**15)
    print("N X u", n, X, u, "nearest", low, -high)
    print("cumulative shells", counts, "upper times 10^15 rounded up",
          -((-bound.numerator*10**15)//bound.denominator))
    # [EXACT COMPUTATION] (a) Concrete row-sum and projection losses.
    w = 0
    while 4*P**(w+1) <= X:
        w += 1
    assert w <= u
    eps = Fr(7*X*Q, B*121**t) + 8*Fr(Q,B*121**n)**2
    assert eps < Fr(1, X)
    assert w == 0 and 121**t > 7*X**2*Q//B
    print("operator loss < 1/X; no full depth-one period in I")


def haar():
    # [EXACT COMPUTATION] (a) Tensor Haar factors on an empty-box surrogate.
    for levels in product(range(5), repeat=4):
        if sum(levels) != 4:
            continue
        vol = Fr(1,16)
        integral = prod(-Fr(1, 4*4**j) for j in levels)
        assert integral == vol**2 / 4**4
    for n in (8,12,16):
        h = 512**n//4
        assert 2*h == 2**(9*n-1)
        assert 4*h < 4*P**(n-3)
    print("Haar shapes and grid scales checked")


if __name__ == "__main__":
    E = {p: local(p) for p in PS}
    print("[EXACT COMPUTATION] (a) sizes", [tuple(len(E[p][j]) for p in PS)
                                             for j in range(1,DEPTH+1)])
    chord_table()
    replay(24292165005)
    perturb(E)
    shells(E)
    certificate(E)
    haar()
