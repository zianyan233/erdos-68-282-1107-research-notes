# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Exact R6-O checks. Run with python3 -B and assertions enabled."""
from bisect import bisect_left
from fractions import Fraction
from math import gcd, isqrt, lcm

if not __debug__:
    raise RuntimeError("assertions required")


def quotient(a, b):
    q, r = divmod(a, b)
    assert r == 0
    return q


def local_map(p, m):
    # Compute H(F(x)) modulo m from x modulo p*m.
    if p == 13:
        u = 26 * pow(43, -1, p*m) % (p*m)
        v = 43 * pow(6, -1, m) % m

        def turn(x):
            y = (u*(x*x+3)-x) % (p*m)
            return (v*quotient(y*y+3, 13)-y) % m
    else:
        assert p == 43
        v = 43 * pow(78, -1, m) % m

        def turn(x):
            y = (26*quotient(x*x+3, 43)-x) % m
            return (v*(y*y+3)-y) % m
    return turn


def layers(p):
    roots = [x for x in range(p) if (x*x+3) % p == 0]
    assert len(roots) == 2
    f = local_map(p, p)
    slope_inv = [pow(f(x+p)-f(x), -1, p) for x in roots]
    for x, inv in zip(roots, slope_inv):
        assert all(((f(x+t*p)-f(x))*inv-t) % p == 0 for t in range(p))
    yield 1, [0]
    m, old = p, roots
    while True:
        yield m, old
        f = local_map(p, m)
        h = m//p
        half = len(old)//2
        new = []
        for i, x in enumerate(old):
            y, inv = f(x), slope_inv[i//half]
            j = 2*(i % half)
            for target in (old[j], old[j+1]):
                digit = quotient(target-y, h)*inv % p
                lift = x+m*digit
                if m <= p**6:
                    assert f(lift) == target
                new.append(lift)
        m, old = p*m, new


def terminal_unit(x, m):
    while m > 1:
        x = local_map(13, m)(x)
        m //= 13
    return x % 13 != 0


def least(left, right, stabilized=False, extra=False):
    m, xs = left
    q, ys = right
    a, residues = (18, (11,)) if stabilized else (6, (3, 5))
    if stabilized:
        assert all((26*r-43) % 9 == 0 for r in residues)
    M = a*m*q

    def factor(d):
        return M//d * pow(M//d, -1, d)

    u, v, w = map(factor, (m, q, a))
    ys = sorted(y*v % M for y in ys)
    best = 5 + 13*M
    offsets = [(r*w-5) % M for r in residues]
    for x in xs:
        for z in offsets:
            t = (u*x+z) % M
            k = bisect_left(ys, M-t)
            while True:
                c = 5 + t + ys[k % len(ys)] + (k//len(ys)-1)*M
                if c >= best:
                    break
                if extra or terminal_unit(c, m):
                    best = c
                    break
                k += 1
    assert 5 <= best < 5+13*M
    return 26*best-43


def greedy(a, b):
    n = (b+a-1)//a
    n += (n+1) % 2
    d = a*n-b
    g = gcd(d, b*n)
    return n, d, g, d//g, b*n//g


def direct(b, turns):
    for i in range(2*turns):
        a, gap, fee = ((26, 43, 1), (43, 78, 3))[i % 2]
        n, d, g, _, b = greedy(a, b)
        if (d, g) != (gap, fee):
            return False
    return True


def replay(b, turns, extra=False):
    guard = 2*26*43*9
    m = guard*(26*43*3)**turns
    marks = []
    for i in range(2*turns):
        a, d, g, c = ((26, 43, 1, 43), (43, 78, 3, 26))[i % 2]
        b %= m
        n = quotient(b+d, a)
        assert 0 < d < 2*a and n % 2 and gcd(b, a) == 1
        assert gcd(d, b*n) == g
        if i % 2 == 0:
            marks.append((n % 13, n % 43))
        m = quotient(m, a*g)
        b = quotient(b*n, g) % m
        assert gcd(b, c) == 1
    assert m == guard
    if extra:
        assert (b+43) % 52 == 26
    return marks


def search(limit):
    L, R = layers(13), layers(43)
    left, _ = next(L), next(R)
    prev = 0
    for N in range(1, limit+1):
        right = next(R)
        b = least(left, right)
        marks = replay(b, N)
        assert all(x in (6, 7) for x, _ in marks[:-1])
        assert all(y in (13, 30) for _, y in marks) and marks[-1][0]
        assert b >= prev
        if N == 19:
            assert b == 84479983321351680424742952297815348917095
            assert marks[-1] == (9, 30) and b % 9 == 0
            assert 12*4**N == 3298534883328
        if N <= 6:
            assert direct(b, N)
        if N <= 2:
            M = 6*559**N
            allgood = [26*n-43 for n in range(5, M+5, 2) if direct(26*n-43, N)]
            assert len(allgood) == 12*4**N and b == min(allgood)
        prev = b
        short = left
        if N < limit or N == 13:
            left = next(L)
        if N == 13:
            archived = least(left, right, extra=True)
            assert archived == 538200939041824084138448535663
            replay(archived, N, True)
        if N in (1, 6, 13, limit):
            stable = least(short, right, stabilized=True)
            assert stable >= b and stable % 9 == 0
            replay(stable, N)
            print("stable", N, stable)
        print("all", N, b, b.bit_length(), flush=True)
    print("terminal marks", marks)


def trace(a, b, steps):
    rows = []
    for _ in range(steps):
        if a == 1:
            break
        n, d, g, c, y = greedy(a, b)
        assert b > 3*a and b % 2 and gcd(a, b) == 1
        assert 0 < d < 2*a and b*(b+d) == a*g*y
        rows.append((a, b, n, d, g))
        a, b = c, y
    return rows


def vp(x, p):
    assert x
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def strip(x, s):
    assert x > 0
    while (c := gcd(x, s)) > 1:
        x //= c
    return x


S0 = 6*559
S = S0*7*1423*19*31*3877


def norms(b, count):
    rows = trace(26, b, count)
    assert len(rows) == count
    assert b % 9 == 0
    ns = [r[2] for r in rows]
    C = [quotient(ns[i]-ns[i+1]-ns[i+2]+ns[i+3], (rows[i][1]//3)**3)
         for i in range(count-3)]
    stack = strip(ns[0]**2+3, S)
    labels = b
    for n in ns:
        labels *= n
    for i, (a, x, n, d, g) in enumerate(rows):
        assert (a, d, g) == ((26, 43, 1), (43, 78, 3))[i % 2]
        M, U = n*n+3, x*x+3*a*a
        assert strip(M, S) == stack
        V = strip(U, S)
        assert gcd(V, stack*labels) == 1
        assert strip(gcd(M, U), S) == 1
        stack *= V
        if i+1 < count:
            assert d*(ns[i+1]+n) == a*M
            assert (ns[i+1]**2+3)*d*d == M*U
        if i % 2 == 0:
            assert (x+43)**2+2028 == 676*M
            if i+1 < len(C):
                assert strip(gcd(C[i], C[i+1]), S0) == strip(M, S0)
                assert all(c % strip(M, S0) == 0 for c in C[i:])
            for p in (13, 43):
                cap = len(ns[i::2])
                t = next((j for j, z in enumerate(ns[i::2]) if (z-n) % p), cap)
                if M % p == 0:
                    assert t == min(vp(M, p), cap)
                else:
                    assert p == 13 and cap == 1
    print("norms", b, "rows", count, "initial, final stack bits",
          strip(ns[0]**2+3, S).bit_length(), stack.bit_length())


def shadow(rows):
    # L*B_j=P(B_i); h=P(r_i), w=P(B_i).
    preds = [[] for _ in rows]
    keys = {}
    losses = [1]*len(rows)
    D = [b-(2*a-d) for a, b, n, d, g in rows]
    for i, (a, b, n, d, g) in enumerate(rows):
        assert D[i] == a*(n-2)
        h, w, L = 2*a-d, b, 1
        z = Fraction(h, a)
        for j in range(i+1, len(rows)):
            A, _, _, gap, fee = rows[j-1]
            s = Fraction(gap, A)
            z = z + z*z/s
            h, w, L = h*(h+gap*L), w*(w+gap*L), A*fee*L*L
            c, y, m, e, _ = rows[j]
            assert w == L*y and z == Fraction(h, L*c)
            assert (L*y-h) % D[i] == 0
            assert (h+L*e) % gcd(D[i], m) == 0
            E = h-L*(2*c-e)
            assert E % gcd(D[i], D[j]) == 0
            keys[i, j] = L
            if E:
                losses[j] *= gcd(D[i], E)
            if E == 0:
                preds[j].append(i)
                assert L*D[j] % D[i] == 0 and Fraction(e, c) < Fraction(d, a)
                assert (j-i+2)*(2*a-d) < 4*a
                if j == i+1:
                    assert g == 1 and a % 2 == 0 and e == 4*(d-a)
                assert not (j == i+2 and a % 2 == 0)
    past = 1
    for j, pred in enumerate(preds):
        if pred:
            assert preds[pred[-1]] == pred[:-1]
            k = pred[-1]
            assert gcd(past, D[j]) % quotient(D[k], gcd(D[k], keys[k, j])) == 0
            losses[j] *= D[k]
            for i in pred[:-1]:
                losses[j] *= keys[i, k]
        assert losses[j] % gcd(past, D[j]) == 0
        past = lcm(past, D[j])
    return [(i, j) for j, p in enumerate(preds) for i in p]


def phase_test(heads, gaps, expected):
    phases = [Fraction(d, a) for a, d in zip(heads, gaps)]
    lengths = []
    for i, s in enumerate(phases):
        x = 2-s
        j = 0
        while x < 2:
            assert j == 0 or x != 2-phases[(i+j) % len(phases)]
            x += x*x/phases[(i+j) % len(phases)]
            j += 1
        lengths.append(j)
    assert lengths == expected
    print("shadow escape", lengths)


def exit_test(b):
    rows = trace(26, b, 3)
    a, _, n, d, g = rows[1]
    c, _, m, e, _ = rows[2]
    assert (a, d, g, c) == (43, 78, 3, 26)
    t = Fraction(a, d)
    delta = Fraction(e, c) - 3*t
    assert delta and m == t*(n*n+3)-n+delta
    L = lcm(t.denominator, delta.denominator)
    bound = L**4 * delta**2 * (delta**2 + 12)
    assert bound.denominator == 1
    assert bound.numerator % gcd(n*n+3, m*m+3) == 0


def controls():
    for b in (2531, 6327):
        exit_test(b)
    phase_test([26, 43], [43, 78], [6, 11])
    A = [8, 11, 16, 13, 16, 11, 8, 13]
    phase_test(A, A[1:]+A[:1], [3, 3, 1, 2, 1, 1, 4, 1])
    cases = [(2, 7, 3), (7, 361, 6), (11, 893, 6), (395, 3719, 12),
             (19636, 373095, 9), (26, 6327, 5), (8, 24292165005, 9)]
    for a, b, count in cases:
        rows = trace(a, b, count)
        assert len(rows) == count
        links = shadow(rows)
        if a == 395:
            assert max(r[0] for r in rows) == 5024
        if a == 19636:
            assert all(r[4] > 1 for r in rows)
        if a == 11:
            assert {(0, 3), (0, 4), (3, 4)} <= set(links)
        if a == 7:
            assert (0, 2) in links
        print("shadow", a, b, links)
    for b in (1279823121495, 798826915100096307, 51835687852798603429136023923):
        norms(b, 6 if b == 1279823121495 else 8)


def adversaries():
    # R4-P step size and divisibility, not a simulation of its infinite code.
    b = 24292165005
    rows = trace(8, b, 9)
    assert [r[0] for r in rows] == [8, 11, 16, 13, 16, 11, 8, 13, 8]
    L, h = 1, 5
    for a, _, _, d, g in rows[:8]:
        h, L = h*(h+d*L), a*g*L*L
    y = rows[8][1]
    assert (L*y-h) % (b-5) == 0
    assert (L*(y+b*b)-h) % (b-5) != 0
    # R5-O first pseudo-digit from its e=100 progression.
    b = 9*5**100
    H = 3**10
    n = (b+43)*pow(26, -1, H) % H
    n += H*((1-n) % 2)
    n += 2*H*((1-n)*pow(2*H, -1, 5) % 5)
    m = 10*H
    low = b//isqrt(isqrt(isqrt(isqrt(b))))
    n += m*((b+low-26*n+26*m-1)//(26*m))
    while gcd(n, b*559*3877) > 1:
        n += m
    delta = 26*n-b-43
    assert n % 5 == 1 and n % 2 and low <= delta+43 < 2*low
    assert 0 < 9*delta < b-9
    assert (26*b*n-9*52) % (b-9) == 9*delta
    assert (n*n+3)*676 != (b+43)**2+2028
    print("R4-P shaped perturbation and R5-O initial progression: separated")


if __name__ == "__main__":
    controls()
    adversaries()
    search(19)
    print("[EXACT COMPUTATION] PASS")
