# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent finite falsification probes. No file access or theorem oracle."""
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, gcd, isqrt, lcm, prod

if not __debug__:
    raise RuntimeError("Assertions required")


def val(a, p):
    assert a
    if isinstance(a, F):
        return val(a.numerator, p) - val(a.denominator, p)
    t = 0
    while a % p == 0:
        a //= p
        t += 1
    return t


def strip(a, primes):
    for p in primes:
        a //= p**val(a, p)
    return a


def unit(n):
    return F(1, n**2)


def trajectory(total, length):
    for _ in range(length):
        a = isqrt(total.denominator // total.numerator)
        if total == unit(a):
            return
        assert unit(a+1) < total < unit(a)
        yield a+1, total
        total -= unit(a+1)


def constants():
    t = F(1, 10**10)
    N = 128
    grid = list(product(range(N+1), repeat=2))
    r = len(grid)-1
    assert r == 16640
    g = (1-F(1, 2) - (8+4*8+1)*t)/2
    assert g > F(1, 5)
    first = 16*N-r*F(1, 5)+(r+r+1)*6*N*t
    second = 18*(r+1)*N*t
    assert first == -F(49999900157, 39062500) < -1
    assert second == F(149769, 39062500) < F(1, 10)
    assert F(1, 5)-second > F(1, 10)
    # Star change of coordinates and its inverse, including missing origin.
    z = [2**j * 3**k-1 for j, k in grid]
    assert z[0] == 0 and len(set(z)) == r+1
    for pivot in (0, 1, r//2, r):
        diff = {i: a-z[pivot] for i, a in enumerate(z) if i != pivot}
        assert len(diff) == r
        assert all(diff.get(i, 0)-diff.get(0, 0) == a for i, a in enumerate(z))
    # Signed grid ratios: both bases 1 mod 25; one close only; nonunits.
    for X, Y, p in [(26, 51, 5), (26, 3, 5), (F(2, 9), 6, 3), (6, 10, 2)]:
        X, Y = F(X), F(Y)
        closeness = max(0, min(val(X-1, p), val(Y-1, p)))
        pos = max(0, -val(X, p))+max(0, -val(Y, p))
        for j, k in product(range(-6, 7), repeat=2):
            if (j, k) == (0, 0):
                continue
            u = X**j * Y**k
            assert u != 1
            if j >= 0 and k >= 0:
                assert -val(u-1, p) <= 6*pos-closeness
            if closeness:
                assert val(u-1, p) >= closeness
                assert 2*max(u.numerator, u.denominator) >= p**closeness
    print("EF grid", r, "margins", first, second, "gcd coefficient", g)


def quad(a, b, m):
    # a+b sqrt(m); only exact norm and multiplication are needed.
    return a*a-m*b*b


def places():
    # u=17+12 sqrt(2), x=16 sqrt(2)/3, R=9/512.
    assert next(trajectory(F(9, 512), 1))[0] == 8
    assert quad(17, 12, 2) == 1 and quad(16, 12, 2) == -32
    assert (17-1)**2 < 2*12**2 < 17**2
    # Squared normalized product, erroneous versus claimed bound:
    # (u-1)/32 > (1-1/u)/32. Correct forms retain the small u^-1.
    expanding = (17, 12)
    reciprocal = (17, -12)
    def mul(i, j):
        a, b = i
        c, d = j
        return (a*c+2*b*d, a*d+b*c)
    assert mul(expanding, reciprocal) == (1, 0)
    bound32 = (1-reciprocal[0], -reciprocal[1])
    wrong32 = mul(expanding, bound32)
    assert wrong32 == (16, 12) and bound32 == (-16, 12)
    assert wrong32[0]-bound32[0] == 32 and wrong32[1] == bound32[1]
    assert mul(wrong32, reciprocal) == bound32
    assert quad(18, 12, 2) == 36
    # x=13 sqrt(2)/2: at 31 the quadratic splits. Extending by sqrt(31)
    # doubles both local degrees AND pole orders, not the normalized sum.
    f, d = 169, 31
    assert 100/F(f, 2)-1 == F(d, f)
    roots = [z for z in range(31) if (z*z-2) % 31 == 0]
    assert len(roots) == 2 and quad(20, 13, 2) == 2*31
    assert sorted(int((20+13*z) % 31 == 0)-int((20-13*z) % 31 == 0)
                  for z in roots) == [-1, 1]
    for ram in (1, 2):
        assert sum(F(ram, 2*ram)*abs(F(o, ram)) for o in (-ram, ram)) == 1
    # x^2=60,n=8, u=31+8 sqrt(15). Ramified numerator factor at 3.
    assert F(64, 60)-1 == F(1, 15) and quad(31, 8, 15) == 1
    assert F(val(quad(30, 8, 15), 3), 2) == F(1, 2)
    # Unique place above 2: w=valuation of norm divided by 2 (also
    # for the inert example). Test both pre-threshold and stable phases.
    for a, b, m, e in [(1, 1, 2, 1), (F(1, 2), F(1, 2), 5, 3)]:
        def w(c, d):
            return F(val(quad(c, d, m), 2), 2)
        A, B = 1, 0
        for k in range(1, 129):
            A, B = A*a+m*B*b, B*a+A*b
            lo, hi = w(A-1, B), w(A+1, B)
            assert w(A, B) == 0
            if k % e:
                assert lo == hi == 0
            elif k % 4 == 0:
                assert lo > 1 and hi == 1
            if k == 1 and m == 2:
                assert lo == hi == F(1, 2)
    for y in (F(1), F(1, 2)):
        wu = F(val(quad(0, y, 2), 2), 2)
        wp = F(val(quad(1, y, 2), 2), 2)
        assert wu and wp == min(0, wu) and wp-1-wu/2 == -1-abs(wu)/2
    # Residue order obstruction, including nonprimitive witnesses.
    tested = 0
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
        for a in range(1, p):
            order = next(j for j in range(1, p) if pow(a, j, p) == 1)
            for j in range(1, 2*p):
                if pow(a, j, p) == p-1:
                    assert val(order, 2) == val(j, 2)+1
                    tested += 1
    assert all(strip(2**k-1, (2, 3, 5, 7, 11, 13)) > 1 for k in range(17, 151))
    print("L265 reciprocal defect witnessed; split/ramified, dyadic, order tests", tested)


def rationals():
    triples = changes = blocks = 0
    for q in range(51, 251):
        C = list(trajectory(F(1, q), 8))
        M = q
        rec = []
        T = []
        B = 1
        for n, R in C:
            u = n*n*R-1
            d, f = u.numerator, u.denominator
            rec.append((d, f))
            old = M
            M = lcm(n, old)
            V = M*M*(R-unit(n))
            assert old**2 % f == 0 and n*d < 4*f and V/d == int(V/d)
            assert n <= old and V == (M//old)**2*(old**2*R)-(M//n)**2
            # Formal variable y=x^2. Trace, both signs and update, via y.
            y = 1/R
            assert 2*(n*n+y)/(n*n-y) == 2+4*F(f, d)
            assert 4*y/(n*n-y) == 4*F(f, d)
            assert 4*n*n/(n*n-y) == 4*F(f+d, d)
            assert y*n*n/(n*n-y) == 1/(R-unit(n))
            T.append((q*B*R, B))
            B *= n
        for i in range(1, len(C)-1):
            n = C[i][0]
            d, f = rec[i]
            prev, nxt = rec[i-1][0], rec[i+1][1]
            assert n*n*prev % (f+d) == n*n*f % nxt == 0
            primes = (2, 3, 5, 11)
            G = strip(gcd((f+d)*f, nxt), primes)
            assert G*strip(n*n*prev, primes) >= strip((f+d)*nxt, primes)
            assert C[i+1][0] <= n**4
            triples += 1
        for i, j in combinations(range(len(C)), 2):
            x, B = T[i]
            y, B2 = T[j]
            ratio = B2//B
            assert ratio*x-y == q*B2*sum(unit(n) for n, _ in C[i:j])
            for p in (2, 3, 5, 7):
                if val(y, p) < val(x, p):
                    a = max(val(n, p) for n, _ in C[i:j])
                    assert val(ratio*x-y, p) == val(y, p)
                    assert 2*a >= val(q*B2, p)-val(y, p)
                    assert val(B2, p) >= 2*val(B, p)+val(q, p)-val(y, p)
                    changes += 1
            blocks += 1
    assert changes
    print("reduced triples", triples, "T blocks", blocks, "strict p-drops", changes)


def box(ns, i, seed):
    # Shift by the cleared prefix; intersect caps backwards.
    w = lcm(seed, *ns[:i])**2
    residual = F(0)
    caps = []
    for n in reversed(ns[:i+3]):
        residual += unit(n)
        caps.append(unit(n-1)-residual)
    left = sum(unit(n) for n in ns[i:i+3])
    assert min(caps) > 0
    return w, w*left, w*(left+min(caps))


def admits(lo, hi, d):
    # A bounded-denominator hit exists iff the closest to the midpoint hits.
    return d > 0 and lo <= ((lo+hi)/2).limit_denominator(d) <= hi


def certify(lo, hi, z):
    d = z.denominator
    assert lo <= z <= hi and ceil(lo*d) == z.numerator
    assert not admits(lo, hi, d-1)


def links():
    for ns, seed, side in [([8, 16, 47], 752, 1), ([8, 16, 481], 480, 2)]:
        data = box(ns, 0, seed)
        end = data[side]
        assert end.denominator == 1
        certify(*data[1:], end)
        if side == 1:
            assert end/seed**2 < sum(map(unit, ns+[250]))
        else:
            assert end/seed**2-sum(map(unit, ns[:2])) == unit(480)
    sigma = F(1, 2)-F(13, 9)/4
    assert (1+F(5, 36))/sigma == F(41, 5)
    for a, b, m in product(range(1, 22), repeat=3):
        assert lcm(F(m, a).denominator, b) == a*b//gcd(a, m*b)
    ns = [n for n, _ in trajectory(F(1, 50), 10)]
    assert ns[:7] == [8, 16, 47, 250, 4209, 194807, 190509154]
    costs, areas = [], {}
    for j in range(8):
        W, l, h = box(ns, j, 1)
        z = W*(F(1, 50)-sum(map(unit, ns[:j])))
        certify(l, h, z)
        costs.append(z.denominator)
        for i in range(j):
            w, a, b = box(ns, i, 1)
            assert W % w == 0 and F(W//w, costs[i]).denominator == costs[j]
            areas[i, j] = (b-a)*(W//w)*costs[j]
            if j-i >= 2:
                assert ns[i]**9 < 4**5*ns[j]**4
            if j-i >= 3:
                assert areas[i, j] >= 1
    assert costs == [50]+[25]*3+[1]*4
    assert areas[2, 4] == F(290518015625, 1225375939089) < 1 < 25*areas[2, 4]
    path = [0]
    while path[-1] < 7:
        path.append(max(j for (i, j), size in areas.items() if i == path[-1] and size < 1))
    assert path == [0, 2, 4, 5, 6, 7]
    print("certified costs", costs, "path", path)


def defects(ns, seed):
    W = [lcm(seed, *ns[:i])**2 for i in range(len(ns)-1)]
    U = [ceil(w*(unit(n)+unit(m))) for w, n, m in zip(W, ns, ns[1:])]
    h = []
    for i, w in enumerate(W[1:]):
        m = w//W[i]
        h.append(F(U[i+1]+w//ns[i]**2, m)-U[i])
        assert h[-1] > -1
    for i in range(len(h)-2):
        n = ns[i+2]
        if W[i]*(unit(n-1)+unit(n)) < 1 and all(
                k.denominator == 1 for k in h[i:i+3]):
            assert not h[i]
    return U, h


def carries_pell():
    ns = [8, 24, 125, 1500, 60000]
    U, defects0 = defects(ns, 24)
    assert U == [10, 2, 1, 5] and defects0 == [1, 0, -F(15044, 15625)]
    assert 576*(unit(124)+unit(125)) < 1
    for i, n in enumerate(ns[:-1]):
        assert sum(map(unit, ns[i:-1]))+F(1, ns[-1]**2-1) < unit(n-1)
    records = list(trajectory(F(1, 18432), 8))
    roots = [n for n, _ in records]
    lifts = [R*lcm(192, *roots[:i])**2 for i, (_, R) in enumerate(records)]
    assert lifts[:7] == [2]*6+[3145168096063177073439746]
    assert roots[4] == roots[3]**2
    assert all(k == 0 for k in defects(roots, 192)[1])
    for q in range(50, 110):
        ns = [n for n, _ in trajectory(F(1, q), 9)]
        if len(ns) >= 5:
            for seed in (q, 1, 48):
                defects(ns, seed)
    for j in range(1, 11):
        s, b, g = 3363, 2378, 2**j
        M = 2*b*g
        for _ in range(j+1):
            n = g*s
            assert 2*(n-1)**2 < M*M < 2*n*n and gcd(n, M) == g
            M = lcm(M, n)
            assert 2*s*s-(2*b)**2 == 2
            b, s = 2*b*s, s*s+2*b*b
            assert F(M, 2*b) == F(g, 2)
            g //= 2
        assert not g
    print("D24 ceilings", U, "normalized defects", *defects0, "Pell V6", lifts[6])


def word():
    # Generate by separator dates, not an exponent state.
    cuts = [5*2**j-2 for j in range(3)]
    roots, ss, weights = [], [], []
    M, s, b = 192, 17, 12
    cheap = []
    for i in range(19):
        t = next(t for t in cuts if t >= i)
        ell = t-i
        assert M == (2*b << ell) and val(b, 2) == i+2 and s*s-2*b*b == 1
        n = s << (ell or 2*i+5)
        if i:
            old = roots[-1]
            assert n*n > old**3
            assert old**2*(old-1)**2 < (2*old-1)*(n-1)**2
        if ell:
            assert 2*(n-1)**2 < M*M < 2*n*n
        else:
            assert 2*(n-1)**2 > M*M
        ratio = n//gcd(n, M)
        assert ratio == (s if ell else s << (i+2))
        if ell:
            assert 2*ratio**2-(M*ratio//n)**2 == 2
        weights.append(M*M)
        roots.append(n)
        ss.append(s)
        M *= ratio
        if ell >= 3:
            cheap.append(i)
        if i < 18:
            s, b = s*s+2*b*b, 2*b*s
    assert roots[0] == 136 and cheap[:5] == [0, 4, 5, 9, 10]
    for i in cheap:
        n = roots[i+2]
        assert weights[i+2]*(2*n-1) < n*n*(n-1)**2
        if i <= 10:
            w, l, h = box(roots, i, 192)
            assert l < 2 < h and h-l < 1
            certify(l, h, F(2))
    for t in cuts[:2]:
        for i in (t-2, t-1):
            w, l, h = box(roots, i, 192)
            p = prod(ss[i:t])**2
            assert 0 < 2-h < 2-l < F(2, p)
            assert not admits(l, h, p//2)
            if i == t-2:
                r = 2-l
                assert r == F(2, p)-w*unit(roots[t])
                d = ceil(1/r)
                assert (h-l > r*r) == (t == 8)
                assert (l <= 2-F(1, d) <= h) == (t == 8)
                assert admits(l, h, d) == (t == 8)
        for i in (t-1, t):
            w, l, h = box(roots, i, 192)
            z = w*(sum(map(unit, roots[i:t+1]))+F(2, weights[t+1]))
            assert l < z < h and (weights[t+1]//w) % z.denominator == 0
    print("LCM and strict margins through", cuts, "reciprocal miss/hit 3/8")


def returns():
    # One-prime exhaustion: past, two seed copies, three block orders.
    def ek(orders):
        i, j, *rest = sorted(orders, reverse=True)
        return i-j, sum(rest)

    layers = checks = 0
    for d, u, v, x, y, z in product(range(6), repeat=6):
        before = [d, d, u, v]
        e0, k0 = ek(before)
        e, k = ek(before+[x, y, z])
        assert k >= k0 and x+y+z-2*sorted([x, y, z])[1] <= e0+e+k
        layers += 1
    # Extract prime powers by descending rank, allowing triple overlaps.
    for B in range(17, 251):
        for r in range(2, min(14, B//8+1)):
            seq = list(trajectory(F(r, B)**2, 3))
            if len(seq) < 3:
                continue
            (n, _), (m, _), (l, tail) = seq
            tail -= unit(l)
            pair = {(0, 1): 1, (0, 2): 1, (1, 2): 1}
            common = gcd(n*m, m*l, l*n)
            for p in range(2, m+1):
                if common == 1:
                    break
                if common % p:
                    continue
                common = strip(common, [p])
                orders = [val(v, p) for v in (n, m, l)]
                top = sorted(range(3), key=orders.__getitem__)[1:]
                pair[tuple(sorted(top))] *= p**orders[top[0]]
            assert common == 1
            a, b, c = pair.values()
            x, y, z = n//(a*b), m//(a*c), l//(b*c)
            assert (a*b*x, a*c*y, b*c*z) == (n, m, l)
            Z = tail*(B*n*m*l//(a*b*c))**2
            k, H = r*n-B, r*n+B
            assert 0 < k < r and Z.denominator == 1
            rhs = 16*r*r*a*a*Z+(z*k*k)**2+(2*r*x*k*a*a*y)**2
            assert rhs >= H and rhs % H == 0
            checks += 1
    assert checks > 500
    # Two consecutive unit equations, modulo 8 before stripping.
    allowed = set()
    for m, n, f, q in product((3, 7), (3, 7), range(1, 8, 2), range(1, 8, 2)):
        if ((1-m)*f-6*q) % 8 == ((1-n)*m*f-6*q) % 8 == 0:
            allowed.add((m, n))
    assert allowed == {(3, 7), (7, 3)}
    for p in (5, 7):
        sums = {tuple(sorted(x*x % p for x in row))
                for row in product(range(1, p), repeat=3) if sum(x*x for x in row) % p == 0}
        assert sums == ({(1, 2, 4)} if p == 7 else set())
    print("layer patterns", layers, "square triples", checks, "transitions", sorted(allowed))


def local():
    # Two genuine strict cells: only the second has integral scaled entry.
    for n, t in [(8, F(12, 11)), (9, F(10, 7))]:
        R, post = ((t+sign/t)**2/(4*n*n) for sign in (1, -1))
        assert unit(n) < R < unit(n-1) and R-post == unit(n)
        assert val(3**(2*val(n, 3))*post, 3) == (-2 if n == 8 else 2)
    ns = [8, 9, 18, 15, 45, 63, 13, 27, 54, 81, 162, 405, 567, 729]
    for j in range(2, len(ns)+1):
        e = max(val(n, 3) for n in ns[:j])
        debits = [3**(2*e)*unit(n) for n in ns[:j]]
        residues = [d.numerator*pow(d.denominator, -1, 243) % 243 for d in debits]
        sq = {x*x % 243 for x in range(243)}
        allowed = {9*x % 243 for x in sq}
        for start in range(243):
            state, maxima, hits = start, [], []
            for d in residues:
                assert d % 3 in (0, 1)
                incoming = state
                state = (state-d) % 243
                if d % 3:
                    if incoming in sq and state in sq:
                        hits.append(len(maxima))
                    maxima.append(state)
            assert sum(x % 3 == 2 for x in maxima) >= len(maxima)//3
            if hits:
                first = maxima[hits[0]]
                shared = set(range(243))
                for i in hits:
                    shared &= {(first-maxima[i]+z) % 243 for z in allowed}
                assert first in shared
            assert all((i-j) % 3 == 0 for i, j in combinations(hits, 2))
    records = 0
    for q in range(50, 129):
        for p in (3, 7, 11, 19):
            prev = 0
            for n, R in trajectory(F(1, q), 6):
                h = val(n, p)
                if h > prev and 2*h > val(q, p):
                    u = p**(2*h)*(R-unit(n))
                    assert val(u, p) == 0
                    assert u.numerator*pow(u.denominator, -1, p) % p not in {a*a % p for a in range(p)}
                    records += 1
                prev = max(prev, h)
    assert records
    print("scaled post orders -2/+2; record-prime losses", records)


if __name__ == "__main__":
    constants()
    places()
    rationals()
    links()
    carries_pell()
    returns()
    local()
    word()
    print("R12-RT-X PASS (finite checks only; L265 defect reproduced)")
