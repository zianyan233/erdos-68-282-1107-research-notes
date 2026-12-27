# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""R14-O. Exact finite controls only. No imports from the project; no writes."""
from itertools import count
from math import gcd, isqrt, prod

if not __debug__:
    raise RuntimeError("assertions required")

O = (8, 11, 16, 13, 16, 11, 8, 13)
A = 2**10 * 11**2
M = 13**3
B = 63081551245
PAIR = 176*A*A
LEGAL = ((4, 11), (6, 9))


def row(i):
    return O[i % 8], O[(i+1) % 8]


def crt(parts):
    m = prod(t for _, t in parts)
    e = [(m//t)*pow(m//t, -1, t) for _, t in parts]
    x = sum(a*u for (a, _), u in zip(parts, e)) % m
    assert all(x % t == a % t for a, t in parts)
    return x, m


def path(b, n):
    xs = [b]
    for i in range(n):
        a, r = row(i)
        b, d = divmod(b*(b+r), a)
        assert not d
        xs.append(b)
    return xs


def step13(x, j, m):
    # One four-row block; input precision 13*m, output m.
    for i in range(4*j, 4*j+3):
        a, r = row(i)
        x = x*(x+r)*pow(a, -1, 13*m) % (13*m)
    x, rem = divmod(x*(x+row(4*j+3)[1]), 13)
    assert not rem
    return x % m


def symbols(x, n, j=0):
    out = []
    for k in range(n):
        d = x % 13
        if d not in LEGAL[(j+k) % 2]:
            break
        out.append(d)
        x = step13(x, j+k, 13**(n-k-1))
    return tuple(out)


def levels(depth, start=0):
    table = [{(): 0}]
    for k in range(depth):
        nxt = {}
        for w, r in table[-1].items():
            for h in range(13):
                x = r+h*13**k
                v = symbols(x, k+1, start)
                if len(v) == k+1:
                    assert v[:-1] == w and v not in nxt
                    nxt[v] = x
        assert len(nxt) == 2**(k+1)
        table.append(nxt)
    return table


def controls():
    for j in (0, 1):
        captures, cont = [], []
        for d in range(13):
            x = d
            for i in range(4*j, 4*j+3):
                a, r = row(i)
                x = x*(x+r)*pow(a, -1, 13) % 13
            if x == 0:
                captures.append(d)
            elif not (x+row(4*j+3)[1]) % 13:
                cont.append(d)
        assert captures == [0, 2, 5, 10] and tuple(cont) == LEGAL[j]
        for x in captures:
            assert all(step13(x+13*h, j, 13) == 0 for h in range(13))
    lags = []
    for y in range(1, 13):
        for k in range(1, 7):
            for r in (16, 8):
                y = y*(1+r*y) % 13
            if not y:
                lags.append(k)
                break
    assert lags == [5, 4, 5, 1, 4, 2, 2, 3, 3, 2, 2, 4]
    print("P first: continue/capture/fail = 2/4/7 at both phases; max lag =", max(lags))


def position():
    data = levels(6)
    assert (A-1) % 169 == 26
    w = symbols(B, 4)
    assert w == (11, 9, 11, 9)
    L = [176*A**k for k in range(3)]
    h = [(B//t) % A for t in L]
    assert h == [87536, 2892, 0]
    centers = {}
    for k, l in enumerate(L):
        for j, table in enumerate(data[:5]):
            for v, z in table.items():
                m2, m11 = 2**(4+10*k), 11**(1+2*k)
                c, m = crt([(B, m2), (B, m11), (z, 13**j)])
                d = (z-B % l)*pow(l, -1, 13**j) % 13**j
                assert c == B % l+l*d and m == l*13**j
                centers[k, v] = c, d
                if j:
                    cp, dp = centers[k, v[:-1]]
                    assert c-cp == l*(d-dp) and d % 13**(j-1) == dp
                if k:
                    cp, dp = centers[k-1, v]
                    assert (A*d+h[k-1]-dp) % 13**j == 0
                    assert (c-cp) % (m//A) == 0
                if k and j:
                    x = centers[k-1, v[:-1]][0]
                    assert (c-x)//(m//(13*A)) in range(13*A)
    # A full *actual* lap with a moving cut and three different lift indices.
    c, _ = centers[2, w]
    assert c == B
    m = PAIR*13**4
    y = path(c, 8)
    mp = m//(169*A)
    out, mm = crt([(y[8], L[1]), (data[2][w[2:]], 169)])
    assert mm == mp and out == y[8] % mp
    carry = (y[8]-out)//mp
    for u in (-1, 1, 19):
        x = path(c+m*u, 8)
        p = prod(x[i]+y[i]+row(i)[1] for i in range(8))
        assert p % 16 == 0 and gcd(p//16, 286) == 1
        assert x[8] == out+mp*(carry+u*(p//16))
    # Compare BOTH children and test all high digits, not just their distance.
    loc = [centers[2, w[:-1]+(s,)][0] for s in LEGAL[1]]
    assert loc[1] == B and loc[0] > B
    z = data[4][(4, 6, 4, 6)]
    d = (z-B)*pow(PAIR, -1, 13**4) % 13**4
    first = d
    points = set()
    for _ in range(13**3):
        points.add(d)
        d = d*pow(A, -1, 13**4) % 13**4
    assert d == first and points == set(range(first % 13, 13**4, 13))
    print("O1: pair digits", h, "absolute children", loc)
    print("O1: lap carry bits", carry.bit_length(), "mod 1000003", carry % 1000003,
          "rotation length", len(points))


def graph():
    # Cross-check lifted states by a flat enumeration of the whole cube.
    xs = levels(3, 1)[3]
    states = {x: symbols(x, 3, 1) for x in range(M) if len(symbols(x, 3, 1)) == 3}
    assert states == {x: w for w, x in xs.items()}
    edges = []
    for x, w in states.items():
        for y, z in states.items():
            if w[2] != z[0]:
                continue
            t = 11*(x+y+11)*pow(x+11, -2, M) % M
            edges.append((x, y, t))
    assert len(edges) == 32
    core = {}
    for c in range(1, M):
        if c % 13 == 0:
            continue
        ok = {0, c, 13*c % M, 169*c % M}
        e = {(x, y) for x, y, t in edges if t in ok}
        while e:
            src = {x for x, _ in e}
            dst = {y for _, y in e}
            f = {(x, y) for x, y in e if x in dst and y in src}
            if e == f:
                core[c] = sorted(e)
                break
            e = f
    assert core == {678: [(1215, 1215)], 1276: [(838, 838)],
                    2030: [(126, 126)], 2056: [(126, 1348), (1348, 2060), (2060, 126)],
                    2108: [(2193, 2193)]}
    print("O2: cube states", sorted(states), "cores", [(c, len(e)) for c, e in core.items()])


def advance(x, i, n, m):
    for j in range(i, i+n):
        a, r = row(j)
        x = x*(x+r)*pow(a, -1, m) % m
    return x


def charts():
    for p, j, choices in [(11, 0, [2, 9]), (11, 2, [4, 5]), (11, 6, [1, 3, 6, 8]),
                          (13, 0, [4, 11]), (13, 4, [6, 9])]:
        end = j+(2 if (p, j) == (11, 0) else 4)
        simple, extra = [], []
        for x in range(1, p):
            b = x
            good = True
            for i in range(j, end):
                a, r = row(i)
                good = good and (2*b+r) % p != 0
                if i+1 == end:
                    assert a == p
                    if (b+r) % p == 0:
                        (simple if good else extra).append(x)
                else:
                    b = b*(b+r)*pow(a, -1, p) % p
                    if (p, j, i) == (11, 2, 3) and x in choices:
                        assert b == 9
        assert simple == choices
        assert extra == ([10] if (p, j) == (11, 6) else [])
    for x in range(10, 121, 11):
        y = advance(x, 6, 3, 121)
        assert y*(y+16) % 121 == 77
    for i in range(1, 8, 2):
        a, r = row(i)
        c = row(i+1)[1]
        disks = [x for x in range(1, r, 2) if (x*(x+r)-a*(r-c)) % (2*r) == 0]
        assert disks == ([1, 7] if r == 8 else [7, 9])
    # Check the actual two-lap pair guard (including look-ahead).
    m = 22*prod(row(i)[0] for i in range(18))
    b = B
    for i in range(18):
        a, r = row(i)
        assert (b+r) % a == 0 and gcd((b+r)//a, 22) == 1
        m //= a
        b = b*((b+r)//a) % m
        assert gcd(b, 22) == 1


def reflected():
    # Same pair guard and exterior lift; start on P, then a finite unit replay.
    p = 127
    for j in range(8):
        x = -row(j)[1]*pow(2, -1, p) % p
        assert advance(x, j, 8, p) != x
    results = []
    for t in (0, levels(6)[6][(4, 6, 11, 6, 4, 9)]):
        b, _ = crt([(B, PAIR), (t, 13**6), (55, p*p)])
        bs = path(b, 13)
        assert all(gcd(x, 22) == 1 for x in bs)
        if t:
            assert all(x % 13 for x in bs)
        else:
            assert all(not x % M for x in bs)
        x, y = bs[4], bs[12]
        z = -x-11
        assert x % p == 98 and z % p == 18 and advance(z, 4, 8, p) == z % p
        assert (y-z) % p == 0 and (y-z) % (p*p) != 0
        assert (y-x) % p and (bs[13]-bs[5]) % p == 0 and (bs[13]-bs[5]) % (p*p)
        # Cross-multiplied q transport without rational reduction.
        assert (bs[13]-bs[5])*x*x*(x+11)**2 == (y-x)*bs[5]**2*16*(y+x+11)
        results.append(11*(x+y+11)*pow(x+11, -2, M) % M)
    assert results[0] == 1 and results[1] % 13 == 2
    print("O2: shared exterior 127^1; P/unit C mod 2197", results)


def lift(a, p, stop):
    # Pick input residues in each block, then invert one row at a time.
    roots = []
    for i in range(stop):
        if p == 2:
            roots.append(1)
        elif (p == 3 and i == 0) or (p == 11 and i == 0):
            roots.append((-a[1] if p == 3 else 9) % p)
        elif a[i-1] % p == 0 or i == 0:
            if p in (11, 13):
                roots.append({(11, 2): 4, (11, 6): 1, (13, 0): 4, (13, 4): 6}[p, i % 8])
            else:
                roots.append(next(x for x in range(1, p) if (x*x+a[i]*a[i+2]) % p == 0))
        else:
            x = roots[-1]
            roots.append(x*(x+a[i])*pow(a[i-1], -1, p) % p)
    y, m = 1, p
    for i in reversed(range(stop)):
        h, r = a[i], a[i+1]
        v = h
        while v % p == 0:
            v //= p
        target = m*(h//v)
        x, l = roots[i], p
        assert x and (x*(x+r)-h*y) % p == 0
        if p == 2 and r % 2 == 0:
            # Both residues mod 4 solve the square constraint through mod 8.
            assert target >= 8 and (x*(x+r)-h*y) % 8 == 0
            l = 4
        loss = 2 if p == 2 and r % 2 == 0 else 1
        while l*loss < target:
            step = l*loss
            assert (x*(x+r)-h*y) % step == 0
            q = ((h*y-x*(x+r))//step)*pow((2*x+r)//loss, -1, p) % p
            x += l*q
            l *= p
        assert (x*(x+r)-h*y) % target == 0
        y, m = x, l
    return y, m


def anchors(a):
    groups = [[] for _ in range(16)]
    residues = []
    for p in count(1009, 2):
        if any(p % k == 0 for k in range(3, isqrt(p)+1, 2)):
            continue
        heads = [(a[i+1] % p, pow(a[i], -1, p)) for i in range(8)]
        for x in range(1, p):
            marks = []
            y = x
            for i, (r, inv) in enumerate(heads):
                if (y+r) % p == 0:
                    marks.append(2*i)
                if (2*y+r) % p == 0:
                    marks.append(2*i+1)
                y = y*(y+r)*inv % p
            if len(marks) == 1 and len(groups[marks[0]]) < 5:
                groups[marks[0]].append(p)
                residues.append((x, p))
                break
        if len(residues) == 80:
            return groups, residues
        assert p < 20000


def high(tag, exponents):
    a = [(2**u*3**v if i % 2 == 0 else O[i % 8]**u*17**v)
         for i, (u, v) in enumerate(exponents)]
    assert all(x > 42 and (x-O[i % 8]) % 143 == 0 for i, x in enumerate(a))
    assert all(y < 2*x and gcd(x, y) == 1 for x, y in zip(a, a[1:]))
    if tag == "bounded":
        assert a[:4] == a[8:]
    else:
        assert all(x < y for x, y in zip(a, a[1:]))
    local = [lift(a, p, end) for p, end in ((2, 9), (3, 9), (11, 10), (13, 8), (17, 8))]
    groups, res = anchors(a)
    b, m = crt(local+res)
    b += 4*m
    bs, ns, ds, slots = [b], [], [], []
    for i in range(8):
        h, r = a[i:i+2]
        assert b > 3*h and gcd(h, b) == 1
        n, rem = divmod(b+r, h)
        assert rem == 0 and n % 2 and h*(n-2) < b < h*n
        assert gcd(r, b*n) == 1
        d = 2*b+r
        slots.extend([n, d])
        ns.append(n)
        ds.append(d)
        b *= n
        bs.append(b)
    for k, g in enumerate(groups):
        q = prod(g)
        assert len(g) == 5 and q > 2**32 * 100000
        assert slots[k] % q == 0
        assert all(gcd(x, q) == 1 for j, x in enumerate(slots) if j != k)
    for i in range(7):
        assert a[i]*ns[i]**2+a[i+2] == a[i+1]*(ns[i]+ns[i+1])
        assert (bs[i]**2+a[i]*a[i+2]) % a[i+1] == 0
        u, v = -a[i+1]**2, 4*a[i]
        for t in range(i+1, min(i+4, 8)):
            assert (v*bs[t]-u) % ds[i]**2 == 0
            if t < 7:
                assert (u*u+a[t]*a[t+2]*v*v) % gcd(ds[i]**2, a[t+1]) == 0
            u, v = u*(u+a[t+1]*v), a[t]*v*v
    # Test the second layer and the first non-automatic digit, at full orders.
    for p in groups[0]:
        base = bs[1]
        q = 1
        while base % (p*q) == 0:
            q *= p
        x = base*pow(a[1], -1, q*q*p) % (q*q*p)
        acc = 0
        for t in range(1, 8):
            assert (ns[t]*a[t]-a[t+1]-x*a[t]-x*x*acc*a[t]) % (q*q*p) == 0
            acc = (acc+a[t]*pow(a[t+1], -1, p)) % p
    print("O3:", tag, "8 exact rows; seed bits", bs[0].bit_length(),
          "private primes", len(res), "largest", res[-1][1])


def payments():
    # Independent reduced-step tests with actual nonunit fees.
    cases = paid = 0
    for a0 in range(3, 57):
        for b0 in range(3*a0+1+(a0 % 2), 3*a0+72, 2):
            if gcd(b0, a0) != 1:
                continue
            a, b, gprod = a0, b0, 1
            for _ in range(5):
                n = (b+a-1)//a
                n += 1-n % 2
                r = a*n-b
                if not r:
                    break
                g = gcd(r, b*b)
                assert g == gcd(r, b*n) and n*n % g == 0
                a, b = r//g, b*n//g
                gprod *= g
                k = b0*b0//gcd(b0*b0, gprod)
                assert gcd(k, a*a0) == 1 and (b*a0-b0*a) % k == 0
                cases += 1
                paid += (g > 1)
    assert paid
    print("O3: fee-adjusted congruences", cases, "nonunit steps", paid)


def switch():
    for b, u, end, marks in [(93, 0, 165, [0]), (165, 0, 195, []),
                             (195, 17, 195, []), (195, 13, 165, [])]:
        a = list(O)+[8]
        a[2] *= 2**(60*u)
        seen = []
        for i, r in enumerate(a[1:]):
            if (2*b+r) % 197 == 0:
                seen.append(i)
            b = b*(b+r)*pow(a[i], -1, 197) % 197
            assert b
        assert b == end and seen == marks
    print("197: enter, move, hold, return verified; finite checks only")


if __name__ == "__main__":
    controls()
    charts()
    reflected()
    position()
    graph()
    high("bounded", [(119, 28), (45, 2), (40, 78), (11, 30),
                     (40, 78), (45, 2), (119, 28), (11, 30)] +
         [(119, 28), (45, 2), (40, 78), (11, 30)])
    high("rising", [(11, 94), (25, 18), (12, 94), (37, 6),
                    (92, 44), (9, 32), (39, 78), (11, 30),
                    (119, 28), (45, 2), (120, 28), (27, 16)])
    payments()
    switch()
