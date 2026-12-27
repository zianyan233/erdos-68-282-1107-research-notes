# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Finite witnesses only. Run from the repository root with python3 -B."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, prod

if not __debug__:
    raise RuntimeError("assertions required")


def order(a, p):
    assert a
    j = 0
    while not a % p:
        j += 1
        a //= p
    return j


def lift(g, dg, y, p, n):
    z, q = 0, 1
    for _ in range(n):
        z += ((y-g(z))//q * pow(dg(z), -1, p) % p)*q
        q *= p
    assert (g(z)-y) % q == 0
    return z


def germ(p, c):
    e = 3 if c == 0 else 2

    def g(z):
        x = c + p**e*z
        return x*(x-1)*(x-1-p)//p**3

    def dg(z):
        x = c + p**e*z
        return (3*x*x-2*(p+2)*x+1+p)//p**(3-e)

    return e, g, dg


def width(word):
    return sum(3-b for b in word)


def undo(p, word, y=0, extra=0):
    """Return word value and normalized derivative mod p^(precision+extra), p^extra."""
    n, unit = extra, 1
    for c in reversed(word):
        e, g, dg = germ(p, c)
        z = lift(g, dg, y, p, n)
        unit = unit*pow(dg(z), -1, p**extra) % p**extra
        y = c+p**e*z
        n += e
    return y, unit


def prob(b, d):
    a = {None: F(2, 5), 0: F(1, 3), 1: F(3, 4)}[d]
    return a if b else 1-a


def words(length, last=None):
    for w in product(range(2), repeat=length):
        yield w, prod(prob(b, d) for b, d in zip(w, (last,)+w))


def cut(n, last=None):
    todo = [((), F(1), last)]
    while todo:
        w, mass, d = todo.pop()
        if width(w) >= n:
            yield w, mass
        else:
            for b in (0, 1):
                todo.append((w+(b,), mass*prob(b, d), b))


def energy(mu, q):
    sums = Counter()
    for x, a in mu.items():
        for y, b in mu.items():
            sums[(x+y) % q] += a*b
    return q*sum(x*x for x in sums.values())


def moran():
    for p in (3, 5, 7):
        roots = (0, 1, 1+p)
        for x in range(p**3):
            a = x*(x-1)*(x-1-p)
            assert (a % p**3 == 0) == any((x-c) % p**germ(p, c)[0] == 0 for c in roots)
        for c in roots:
            e, g, dg = germ(p, c)
            assert all(dg(z) % p == dg(0) % p and dg(0) % p for z in range(p))
            assert len({g(z) % p**3 for z in range(p**3)}) == p**3
        for c in (0, p):
            assert all((c+p*p*z)*(c+p*p*z-p)//p**3 == (1 if c else -1)*z+p*z*z
                       for z in range(p**2))
    for n in range(1, 16):
        q = 3**n
        mu, direct = Counter(), Counter()
        for w, a in cut(n):
            assert width(w[:-1]) < n <= width(w) <= n+2
            mu[undo(3, w)[0] % q] += a
        for w, a in words((n+1)//2):
            direct[undo(3, w)[0] % q] += a
        assert mu == direct and sum(mu.values()) == 1
        if n == 3:
            assert sorted(mu.values()) == [F(1, 10), F(3, 10), F(3, 5)]
    for d in range(9):
        rows = defaultdict(Counter)
        for x, a in mu.items():
            z = (x+3*x*x) % q
            rows[z % 3**d][z//3**d % 3**6] += a
        for row in rows.values():
            assert max(row.values()) <= F(3, 4)*sum(row.values())
    sub = Counter()
    for x in mu:
        sub[x] = mu[x] if x % 3 else mu[x]/2
    assert energy(sub, q) < energy(mu, q)
    print("Moran depths 1..15: final support", len(mu), "restricted fourth moment smaller")


def forward():
    # Compare split, restricted by a single width total, with independent fixed-length enumeration.
    n, p = 16, 3
    w = n//4
    split, full, cases = Counter(), Counter(), set()
    for U, a in cut(w):
        u = width(U)
        for V, b in cut(n-u-w, U[-1]):
            v = width(V)
            j = u+v+w-n
            assert 0 <= j < 3 and u+2*v >= n
            z, dv = undo(p, V, 0, w)
            base, du = undo(p, U, z, n-u)
            for W, c in words(8-len(U)-len(V), V[-1]):
                path = U+V+W
                y = undo(p, W)[0]
                Vy = undo(p, V, y, w)[0]
                Y = (Vy-z)//p**v * pow(dv, -1, p**w) % p**w
                actual = undo(p, path)[0] % p**n
                assert (base+p**(u+v)*du*dv*Y-actual) % p**n == 0
                for d in (1, 3, 8):
                    if d <= len(U):
                        t = width(U[:d])
                        cases.add("outer")
                    elif d <= len(U)+len(V):
                        t = u+width(V[:d-len(U)])
                        cases.add("middle")
                    else:
                        t = u+v+width(W[:d-len(U)-len(V)])
                        cases.add("suffix")
                    split[d, t, actual] += a*b*c
    for path, mass in words(8):
        x = undo(3, path)[0] % p**n
        for d in (1, 3, 8):
            full[d, width(path[:d]), x] += mass
    assert full == split and len(cases) == 3
    # Equal-precision words (0,1),(1,0), and a pair of unequal widths.
    for A, B in [((0, 1), (1, 0)), ((0,), (1,))]:
        ratios = set()
        for y in range(9):
            da = undo(3, A, y, 9)[1]
            db = undo(3, B, y, 9)[1]
            ratios.add(da*pow(db, -1, 3**9) % 3**9)
        assert len(ratios) > 1
    print("Markov forward split: all three positions, Taylor, two derivative pairs", len(split))


def chart():
    q = 3**7
    L = lambda z: (z+3*z*z) % q
    H = {L(z): z for z in range(q)}
    assert len(H) == q
    for x in range(q):
        for t in (3*H[x], -1-3*H[x]):
            assert (t+t*t-3*x) % q == 0  # the switched first polynomial
            z = H[L(t)]
            assert (z+z*z-3*x) % q == 0
    for bits in product((1, -1), repeat=7):
        y = 0
        for b in reversed(bits):
            y = (b-1)//2 + 3*b*y
        assert (2*y+1+2*sum(3**j*prod(bits[:j+1]) for j in range(7))) % q == 0
    # Fan-Liao scaling: a = 1 - 1/9.  q f(z) = 8 z + 1/z.
    def inv(y, c, n):
        # f(c+9t)=y after multiplying by c+9t.
        g = lambda t: (8*(c+9*t)**2+1)//9-y*(c+9*t)
        dg = lambda t: 16*(c+9*t)-9*y
        return c+9*lift(g, dg, 0, 3, n)

    xs = [0]
    for j in range(4):
        xs = [inv(x, c, 2*j) for c in (-1, 1) for x in xs]
        assert len({x % 9**(j+1) for x in xs}) == 2**(j+1)
        for x in xs:
            assert (8*x*x+1) % 9 == 0
    # Exact all-target prefix count at 8 summands, not the limiting slice assertion.
    m = 9**4
    counts = Counter({0: 1})
    for _ in range(8):
        new = Counter()
        for x in xs:
            for y, b in counts.items():
                new[(x+y) % m] += b
        counts = new
    assert len(counts) == m and sum(counts.values()) == 16**8
    print("Tate chart, rational inverse tree: covered sum residues", len(counts))


def graphs():
    # A two-preimage stripping step for a genuinely rational map.
    # p f(x)=x(x-1)/(1+p*x).  q P(f(x)) with P(y)=p*y^2+b*y.
    # High part of P has order 1. Q has integral series, high order 0,
    # and Q vanishes on both preimages, including for b divisible by p.
    for p in (3, 5, 7):
        for b in range(-5, 6):
            N = 12
            R = [0, -1]+[(p+1)*(-p)**(j-2) for j in range(2, N)]
            Q = [b*R[j]+sum(R[i]*R[j-i] for i in range(j+1)) for j in range(N)]
            assert any(c % p for c in Q[2:])
            assert sum(Q) % p**(N-4) == 0
            for c in (0, 1):
                for y in range(p):
                    # Solve x(x-1)/p = y(1+p*x), x=c+p*z.
                    G = lambda z: (2*c-1)*z+p*z*z-y*(1+p*(c+p*z))
                    D = lambda z: 2*c-1+2*p*z-p*p*y
                    x = c+p*lift(G, D, 0, p, 6)
                    assert (sum(t*x**i for i, t in enumerate(Q))-p*(p*y*y+b*y)) % p**6 == 0
    cases = 0
    for word, mass in words(6):
        for j in (1, 3, 5):
            U, V = word[:j], word[j:]
            q, r = width(U), width(V)
            n = 12
            y = 7
            z = undo(3, V, y, n)[0]
            z0 = undo(3, V, 0, n)[0]
            x = undo(3, U, z, n+r)[0]
            x0 = undo(3, U, z0, n+r)[0]
            assert (x-x0) % 3**(q+r) == (z-z0) % 3**r == 0
            for ns in ((21, 13, 4), (q+r+4, r+5, 3)):
                A, B, C = ns
                R = max(A-q-r, B-r, C)
                assert R <= n
                u, v, w = R+q+r-A, R+r-B, R-C
                assert min(u, v, w) == 0
                assert u-v == q+B-A
                raw = F(x*x-x0*x0, 3**A)+F(z-z0, 3**B)+F(y, 3**C)
                old = 3**u*((x*x-x0*x0)//3**q)+3**v*(z-z0)
                assert raw == F(old//3**r+3**w*y, 3**R)
                cases += 1
        # Loss for square: min(v(2 W(0)),t) from its two Taylor coefficients.
        c = undo(3, word)[0]
        loss = min(order(2*c, 3), width(word)) if c else width(word)
        for y in (0, 1, 2, 4):
            assert 2*undo(3, word, y, 3)[0] % 3**loss == 0
    for state in (0, 1):
        whole = dict(words(6, state))
        for j in (1, 3, 5):
            assert whole == {U+V: a*b for U, a in words(j, state)
                             for V, b in words(6-j, U[-1])}
    print("Rational stripping, mixed graph scalings", cases, "and conditional gaps")


def crt_and_tail():
    stats = Counter()
    totals = set()
    for A, B in product(product(range(2), repeat=5), repeat=2):
        flags = []
        # Endpoint 4, four observations. Last letter supplies one extra digit.
        for j, i in enumerate((0, 1, 2, 3)):
            moduli, outputs = [], []
            for p, path in ((3, A), (5, B)):
                t = width(path[i:4])
                assert t == width(path[i:3])+width(path[3:4]) and t >= 4-j
                R = p**(1+t)
                x = undo(p, path[i:])[0] % R
                moduli.append(R)
                outputs.append(x*x % R)
            q, r = moduli
            x, y = outputs
            z = (x*r*pow(r, -1, q)+y*q*pow(q, -1, r)) % (q*r)
            assert (z % q, z % r) == (x, y)
            assert (F(z, q*r)-F(x*pow(r, -1, q), q)-F(y*pow(q, -1, r), r)) % 1 == 0
            flags.append((z+j) % (q*r)*4 < q*r)
        totals.add((width(A[:4]), width(B[:4])))
        stats[tuple(flags)] += 1
    assert len(totals) == 25 and sum(stats.values()) == 1024
    for b in (2, 3, 5):
        for L in range(1, 24):
            assert sum(F(1, b**(2+k)) for k in range(L)) == F(1, b*b)*(1-F(1, b**L))/(1-F(1, b))
    for M in range(2, 32):
        for start in (F(-3, 7), F(0), F(11, 12)):
            arc = F(1, 5)
            hits = sum((F(x, M)-start) % 1 < arc for x in range(M))
            assert abs(F(hits, M)-arc) <= F(1, M)
    for n in (3, 4):
        hist = Counter()
        moments = [0]*(n+1)
        for flags, count in stats.items():
            hist[sum(flags[:n])] += count
            for r in range(n+1):
                moments[r] += count*factorial(r)*sum(all(flags[j] for j in S)
                                                    for S in combinations(range(n), r))
        for k in range(n+1):
            u = 0
            for j in range(n-k+1):
                u += (-1)**j*comb(k+j, k)*moments[k+j]//factorial(k+j)
                assert (-1)**j*(u-hist[k]) >= 0
            assert u == hist[k]
    # Fixed terminal precision under the ordinary ternary two-branch code.
    for l in range(1, 8):
        xs = {0}
        for n in range(l):
            xs = {c+3*lift(lambda z: (2*c-1)*z+3*z*z, lambda z: 2*c-1+6*z,
                           y, 3, n) for c in (0, 1) for y in xs}
        assert 0 in xs and len(xs) == 2**l
    print("CRT paths", sum(stats.values()), "width pairs", len(totals), "factorial sums", moments)


def powers(p, u, m, unit):
    q = p**u
    g = q*unit
    v = order(m, p)
    P = q*p**v
    special = (p, m) == (2, 2)
    k = P+(q//2 if special else q)-2
    modulus = P*q
    # Actual unscaled Cui-Ma digits, including the nonunit branch.
    values = {pow((g-1)*(a+b*g), m, modulus) for a, b in product((0, 1), repeat=2)}
    assert values == {pow((g-1)*(a+b*g+c*g*g), m, modulus)
                      for a, b, c in product((0, 1), repeat=3)}
    S = {0}
    for _ in range(k-1):
        S = {(s+y) % modulus for s in S for y in values}
    bad = q//2-2 if special else q-2
    assert any((bad+P*j)*pow(g-1, m, modulus) % modulus not in S for j in range(q))
    assert len({(s+y) % modulus for s in S for y in values}) == modulus
    if special:
        # All targets at the third lift, with the reserved unit count for the last lift.
        # Independent full sumsets on the original digits modulo the third lift.
        M = 2*q**3
        sq = {pow((g-1)*(a+b*g+c*g*g), 2, M)
              for a, b, c in product((0, 1), repeat=3)}
        U = {0}
        for _ in range(k):
            U = {(x+y) % M for x in U for y in sq}
        assert len(U) == M
        for r in range(q//2-1, q-1):
            mod = 2*q**3
            covered = set()
            for b in range(r+1):
                for s in range(q-1-r, k-r+1):
                    assert r+s >= q-1
                    for d in range(r+1):
                        # d of the r third digits on, b of the second digits on
                        t = r+b*(2*g+g*g)+s*g*g+d*(2*g*g+g**4)+2*g**3*min(b, d)
                        covered.add(t % mod)
            assert covered == set(range(r, mod, 2*q))
            if q == g == 4 and r == 1:
                frozen = {(1+b*(2*g+g*g)+s*g*g+2*g*g*d) % mod
                          for s in range(q-1, k-r+1) for b, d in product((0, 1), repeat=2)}
                assert covered-frozen == {33, 57}
            for N in (3, 4, 5):
                span = {0}
                for i in range(q-1):
                    x = 1+g if i < r else 1
                    a = 1 if i < r else g
                    d = g**N if i < r else g**(N-2)
                    change = a*a*((x+d)**2-x*x)
                    assert order(change, 2) == u*N+1
                    step = change//(2*q**N)
                    span |= {(z+step) % q for z in span}
                assert len(span) == q
    return k


def waring():
    cases = [(2, u, m) for u in (2, 3, 4) for m in (2, 3, 4, 6)]
    cases += [(3, u, m) for u in (1, 2) for m in (2, 3, 5, 9)]
    cases += [(5, 1, m) for m in (2, 5, 10)] + [(7, 1, 7)]
    count = 0
    for p, u, m in cases:
        for unit in (-1, 1, 1+p):
            k = powers(p, u, m, unit)
            if (p, u, m) == (3, 1, 2):
                assert k == 4
            count += 1
    print("Cui-Ma lower obstructions and coverage", count, "cases; dyadic squares",
          [powers(2, u, 2, 1) for u in (2, 3, 4)])


if __name__ == "__main__":
    moran()
    forward()
    chart()
    graphs()
    crt_and_tail()
    waring()
    print("All finite exact checks passed.")

