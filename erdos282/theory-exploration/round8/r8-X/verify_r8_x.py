# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""R8-X. Exact arithmetic only; run with python3 -B, assertions enabled."""
from collections import defaultdict
from fractions import Fraction as F
from math import gcd, isqrt


def square_root(v):
    w = isqrt(v)
    assert w*w == v
    return w


def cut(a, b):
    assert 0 < a < b and gcd(a, b) == 1
    n = (b+a-1)//a
    d, e = a*n-b, a*n+b
    assert 0 < d < a
    g = gcd(b, n)
    h = gcd(d, e)//g
    f = g*h
    assert h in (1, 2) and a % 2
    x, y = square_root(d//f), square_root(e//f)
    assert d == f*x*x and e == f*y*y and gcd(x, y) == 1
    v = f*x*y
    c = gcd(v, b*n)
    assert c % g == 0 and g*g % c == 0
    A, B = v//c, b*n//c
    assert F(a, b)**2-F(1, n*n) == F(A, B)**2
    m = (B+A-1)//A
    D = A*m-B
    assert m > n and 0 < D < A
    K = 4*a*h*x*m-g*h*h*y**3
    assert K*y == 4*a*(c//g)*D-g*h*h*x**4
    J, rem = divmod(K*K+g*g*h**4*x**6, a)
    assert rem == 0 and J % (2*h**3) == 0
    assert K % h == 0
    K //= h  # normalized: t = sqrt(g*h)*(K_original/h)
    j = g*J//(2*h)
    assert j == 8*a*d*m*m-4*c*A*e*m+a*a*n**3+3*b*b*n
    assert 2*a*j == f*K*K+d**3
    U = F(f*K*K, d**3)
    V = F(d*d, 4*a*c*D)
    R = 1+F(2*a*c*D-d*d, e*e)
    assert R*e*e == 2*a*c*(A*m+B)
    if f == 1:
        assert (a % 4, n % 4, b % 4) == (1, 1, 0)
        assert (K-4*x*m+y**3) % 16 == (j-n+4*m) % 8 == 0
        assert gcd(a*n, x*y) == gcd(K, a*x) == 1
        assert (n*K*K-j*x*x+4*x**4*D-8*a*D*D) == 0
        if A % 3:
            assert b % 3 == 0
            if j == 1:
                assert D % 3 != 1
    return (A, B), (a, b, n, c, f, x, y, K, j, d, U, V, R)


def four():
    state = (421, 22680)
    trace, roots = [], []
    for _ in range(3):
        state, row = cut(*state)
        trace.append(row)
        roots.append(row[2])
    roots.append((sum(state)-1)//state[0])
    assert roots == [54, 783, 16042, 6505022]
    assert state == (811, 5275572120)
    _, _, _, c, f, x, _, K, _, _, _, V, R = trace[0]
    _, _, _, C, F1, X, _, L, _, _, _, W, _ = trace[1]
    j2, U2 = trace[2][8], trace[2][10]
    P = c**3*F1**2*L**3*X
    T = 64*j2*C**2*f**2*x**3*K
    assert P*T != 0
    assert F(P, T) == (1-W)**3 / ((1+U2)*R*(1-V))
    print("ordinary four:", roots, "c:", [r[3] for r in trace], "P-T:", P-T)


def scan():
    pairs = triples = primitive = 0
    types = set()
    for a in range(3, 200, 2):
        for d in range(1, a):
            if gcd(a, d) != 1:
                continue
            for n in range(4, 150):
                v2 = d*(2*a*n-d)
                if isqrt(v2)**2 != v2:
                    continue
                b = a*n-d
                v = isqrt(v2)
                if b*n % v == 0:
                    continue
                (A, B), row = cut(a, b)
                pairs += 1
                g = gcd(b, n)
                types.add((row[4]//g, g > 1, row[3] > g))
                m = (B+A-1)//A
                w = (A*m)**2-B*B
                if isqrt(w)**2 == w:
                    triples += 1
                    if row[4] == 1 and gcd(B, m) == 1 and B % 2 == 0:
                        primitive += 1
                        assert row[8] % 12 == 5
                        assert a % 8 == 1 and n % 8 == A % 8
    assert (pairs, triples, primitive, len(types)) == (1974, 33, 0, 6)
    print("pair scan:", pairs, "triples:", triples, "types:", len(types))


def two_only():
    count = 0
    for t in range(7, 200, 4):
        k = t**3
        x = 2*t*(t**8//2048)+1
        a = (k*k+x**6)//2
        f = 4*a
        D = k*x**3//16
        D += (x**4*pow(f, -1, k)-D) % k
        D += k*((x**4-t*k-f*D)*pow(f*k, -1, x) % x)
        y, rem = divmod(f*D-x**4, k)
        assert rem == 0
        n, rem = divmod(x*x+y*y, 2*a)
        assert rem == 0
        b = a*n-x*x
        (A, B), row = cut(a, b)
        assert row[3:9] == (1, 1, x, y, k, 1)
        m = (B+A-1)//A
        assert D == A*m-B
        v2 = D*(2*A*m-D)
        assert isqrt(v2)**2 != v2
        count += 1
    print("R7 H=1 two-state controls, third nonsquare:", count)


def profiles(q, p):
    # Necessary projection only: keep n,m units, both signed gaps square.
    # At 2 require split a,A,n,m and b divisible by 4.
    sq = {i*i % q for i in range(q)}
    units = [i for i in range(q) if i % p and (p != 2 or i % 4 == 1)]
    graphs = defaultdict(lambda: defaultdict(set))
    for a in range(q):
        for b in range(q):
            if gcd(gcd(a, b), p) != 1:
                continue
            if p == 2 and (a % 4 != 1 or b % 4):
                continue
            for n in units:
                d, e = (a*n-b) % q, (a*n+b) % q
                if d not in sq or e not in sq:
                    continue
                B = b*n % q
                for A in range(q):
                    if (A*A-d*e) % q or (p == 2 and A % 4 != 1):
                        continue
                    for m in units:
                        if (A*m-B) % q not in sq or (A*m+B) % q not in sq:
                            continue
                        s = (8*a*d*m*m-4*A*e*m+a*a*n**3+3*b*b*n) % q
                        graphs[s][a, b, n].add((A, B, m))
    result = []
    for _ in range(3):
        result.append(sorted(s for s, graph in graphs.items() if graph))
        graphs = {s: {v: out & g.keys() for v, out in g.items() if out & g.keys()}
                  for s, g in graphs.items()}
    return result


def exponents():
    l = F(208, 125)
    h = 1/(l-1)-1
    u = F(3, 2)+h/3
    t = 2*h/3-l*(2*l-3)
    low, high = 4+u*(2*l-6), 4+l*(2*u-6)
    gap = 5*h+14-5*l+l*l*(7-6*l)
    assert t < 0 and u < 3 and 7-6*l < 0
    assert -F(459, 1000) < low <= high < -F(430, 1000)
    assert max(l*high, 2*l*l*t, 4*(1-l)-low) < low
    assert 1-l < t
    assert gap == -F(8472676, 162109375)
    print("h,u,V interval,gap:", h, u, low, high, gap)


def nonsquare():
    # sqrt(A)=9, sqrt(B)=56 sqrt(2); same square class after one step.
    r = F(81, 6272)
    assert F(1, 81) < r < F(1, 64)
    nxt = r-F(1, 81)
    assert nxt == F(17**2, 2*504**2)
    assert F(1, 42**2) < nxt < F(1, 41**2)
    assert 42**3 > 9**5
    print("class 2, roots 9,42; sqrt(2) coefficient of j:",
          -8*9*56*42**2-4*17*56*42)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions required")
    four()
    scan()
    two_only()
    for q, p in ((2, 2), (4, 2), (8, 2), (16, 2), (3, 3), (9, 3), (5, 5), (7, 7)):
        rows = profiles(q, p)
        if q == 3:
            assert rows == [[2]]*3
        if q == 16:
            assert rows[1] == [5, 13]
        print("mod", q, "1/2/3 edges:", *rows)
    nonsquare()
    exponents()
