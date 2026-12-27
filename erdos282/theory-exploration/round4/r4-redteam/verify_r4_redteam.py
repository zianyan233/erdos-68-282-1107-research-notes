# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""[EXACT COMPUTATION] Independent finite R4 probes. No project code imported."""
from bisect import bisect_left
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd, isqrt, lcm, prod
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def vp(x, p):
    assert x
    n = 0
    while x % p == 0:
        x //= p
        n += 1
    return n


def crt(a, b, m, n):
    return a + m * (((b-a)*pow(m, -1, n)) % n)


def square():
    for s, area, front in [(F(1, 2), F(111351969, 114695222), F(128547985, 114695222)),
                            (F(17, 32), F(1744514181, 1835123552), F(2090381913, 1835123552))]:
        for k in range(1, 42):
            x = (1-s)*2**(k-1)
            h = 2*x+s
            w, y, c = (h*i/57347611 for i in (45480882, 65711170, 2510153))
            p, b = w+h-c, 2*(h-w)
            assert p+y == h*166029510/57347611 and 3*w == 2*(c+y)
            assert w+c-y < 0 and p+c < 2*y and p > y+c
            if k > 1:
                assert x+b > 1 and p+c-y > 1
                continue
            assert b > x > c and x+b < 2 and x+b+max(0, 1-2*x) == front
            sf, fluct = s+(b+F(7, 25))/2, c+(y+F(1, 10))/2
            assert p+c-y == area and max(area, sf, fluct) < F(49, 50)
            assert y/2 < F(87, 100) and y+F(1, 10) < 2-2*c
            print("S", s, "area, SF, V, fluctuation:", area, sf, y/2, fluct)
    # Enumerate by actual a, not prime-root lifts. Include non-squarefree P.
    states = set()
    for p in (5, 13, 25, 65, 125):
        q, H = p*p, 3*p
        roots = Counter((-a*a) % q for a in range(q) if gcd(a, p) == 1)
        assert all(roots[j] == roots[(j+p) % q] for j in range(q))
        assert sum(roots[j] for j in range(p)) == sum(gcd(i, p) == 1 for i in range(p))
        good = {j for j in range(H, 2*H) if all(j % (d*d) for d in range(2, isqrt(j)+1))}
        old = len(states)
        for a in range(2*q, 4*q):
            if gcd(p, a) != 1:
                continue
            for b in range(H+(-a*a-H) % q, 2*H, q):
                if b not in good:
                    continue
                u = (a*a+b)//q
                assert u*q == a*a+b and u*(p-1)**2 < a*a
                assert F(u, a*a)-F(1, q) == F(b, (a*p)**2)
                assert not any(u % (d*d) == 0 and a % d == 0 for d in range(2, isqrt(u)+1))
                z = 1+isqrt(((a*p)**2-1)//b)
                assert b*(z-1)**2 < (a*p)**2 <= b*z*z
                states.add((p, a, b))
        assert len(states)-old == 2*sum(roots[b % q] for b in good)
    word = (2, 5, 13, 910)
    for i, (a, m) in enumerate(zip((58, 9, 29, 1), (14, 14, 70, 910))):
        r = sum(F(1, x*x) for x in word[i:])
        assert r == F(a, m*m) and r*(word[i]-1)**2 < 1
        assert next(z for z in range(1, m+1) if (z*z*r).denominator == 1) == m
    # A fixed RHS: exhaust the original box before forming any root fractions.
    for M, D, Z in ((32, 2, 55), (64, 3, 150), (192, 1, 1024)):
        assert 8*D*Z < M*M
        pairs = [(m, t, x) for m in range(M, 2*M) for t in range(D, 2*D)
                 for x in range(1, Z+1) if gcd(x, t) == 1 and (x*x+t*t) % (m*m) == 0]
        seen = set()
        for m, t, x in pairs:
            assert gcd(t, m) == 1
            i = x*pow(t, -1, m*m) % (m*m)
            j = (i*t-x)//(m*m)
            assert (i*i+1) % (m*m) == 0 and gcd(j, t) == 1
            assert 0 < F(i, m*m)-F(j, t) <= F(Z, D*M*M)
            assert (m, i) not in seen
            seen.add((m, i))
        if M == 192:
            assert len(pairs) == 1
    # Integrate exactly on a grid between all changes, including wrap, ties and duplicates.
    for q, h in [(32, 4), (51, 3), (80, 1)]:
        pts = [0, 0, 1, h, 2*h, q-1, q//2, q//2+1]
        centers = range(0, q-2*h, 2*h+1)
        n, r = len(pts), len(centers)
        def dist(x):
            return min(x % q, -x % q)
        mu = F(4*h*n, q)
        energy = (sum(max(0, 4*h-dist(x-y)) for x in pts for y in pts)-q*mu**2)/(2*h)
        assert energy == sum((sum(dist(F(2*j+1, 2)-x) <= 2*h for x in pts)-mu)**2
                             for j in range(q))/(2*h)
        mean = 0
        for j in range(2*q):
            count = sum(dist(x-y-F(j, 2)) <= h for x in pts for y in centers)
            assert max(0, count-r*mu)**2 <= r*energy
            if j % 2:
                mean += count
        assert mean == 2*h*n*r
    M, D, Z = 128, 2, 800
    assert 8*D*Z < M*M and 4*D*(2*Z+1) < M*M
    for m in range(M+1, 2*M, 2):
        x = 1+D*m*(Z//(D*M))
        i = x*pow(D, -1, m*m) % (m*m)
        assert gcd(x, D*m) == 1 and x <= 2*Z+1 and (i*D-x) % (m*m) == 0
        assert [(t, i*t % (m*m)) for t in range(D, 2*D)
                if 0 < i*t % (m*m) <= 2*Z+1 and gcd(t, i*t % (m*m)) == 1] == [(D, x)]
    print("S distinct minimal front states", len(states), "varying RHS hits", M//2)


def odd_rows(a, b, limit):
    rows = []
    for _ in range(limit):
        n = 2*((b+a-1)//(2*a))+1
        assert (n-2)*a < b <= n*a
        d = a*n-b
        if not d:
            break
        r = F(a, b)-F(1, n)
        g = b*n//r.denominator
        assert g == gcd(d, b*b) and d == g*r.numerator
        rows.append((a, b, n, d, g))
        a, b = r.numerator, r.denominator
    return rows


def clock():
    cases = erased = 0
    for a, b in [(395, 3719), (157, 1137), (14, 183), (19636, 373095), (2, 15)]:
        rows = odd_rows(a, b, 12)
        for k, end in combinations(range(len(rows)+1), 2):
            z = rows[k:end]
            if len(z) < 2:
                continue
            B = z[0][1]
            j = gcd(B, lcm(*(r[4] for r in z[:-1])))
            D = B//j
            U = [F(r[3], r[0]) for r in z]
            V = [sum((1/u for u in U[:i]), F(0)) for i in range(len(z))]
            H = lcm(*(u.denominator for u in U))
            L = lcm(*(u.numerator for u in U[:-1]))
            for i, row in enumerate(z):
                err = row[2]-U[i]-F(B, z[0][0])-F(B, z[0][0])**2*V[i]
                assert err.numerator % D**3 == 0 and gcd(err.denominator, D) == 1
            for h in range(k+1):
                mods = [w[1] for w in rows[h:k+1]]
                M = lcm(*mods)
                J = M//D
                assert prod(w[4] for w in rows[h:k]) % ((M//B)**2) == 0
                assert lcm(*(w[4] for w in rows[h:end-1])) % J == 0
                erased += M != B
                cases += 1
                for idx in (list(combinations_with_replacement(range(len(z)), 2)),
                            list(combinations(range(len(z)), len(z)//2)) if len(z) <= 7 else []):
                    if not idx:
                        continue
                    r = len(idx[0])
                    decode = D*D > 2*r*H and D > j*j*r*L*V[-1]
                    sig, inv, joint = {}, {}, {}
                    for I in idx:
                        key = (sum(U[i] for i in I), sum(V[i] for i in I))
                        n = sum(z[i][2] for i in I)
                        q = n % D**3
                        assert sig.setdefault(key, q) == q
                        if decode:
                            assert inv.setdefault(q, key) == key
                        js = tuple(n % m**3 for m in mods)
                        assert joint.setdefault(n % M**3, js) == js
                    assert len(set(joint.values())) == len(joint) <= J**3*len(sig)
    assert erased
    for v in range(1, 401):
        b = lcm(*range(1, v+1))
        assert b <= 4**v and lcm(*range(1, 1+(v+1)//2))*comb(v, v//2) % b == 0
    assert 2+4+3*4 == 18
    print("O all-cohort windows", cases, "including erasures", erased)


def sqrt_lift(a, p, n):
    z = next(i for i in range(p) if (i*i-a) % p == 0)
    q = p
    while q < p**n:
        q *= q
        z = (z-(z*z-a)*pow(2*z, -1, q)) % q
    return z % (p**n)


def turns(m, e):
    # Lift the two local fixed points by square roots; preserve exact division
    # information in a shrinking integer modulus, not a floating orbit.
    k = m+3
    b = crt((-43+13*sqrt_lift(-12, 13, k)) % 13**k,
            (-43+sqrt_lift(-2028, 43, k)) % 43**k, 13**k, 43**k)
    B = crt(b, 3**e if e % 2 else 7*3**e, 559**k, 4*3**(e+1))
    assert B % 4 == 3 and vp(B, 3) == e and gcd(B, 559) == 1
    D = B//3
    assert D > 9*m*(3877*m) and D*D > 2*m*1118
    q, x, digits = B**3*4*559*(26*129)**m, B, []
    for i in range(2*m):
        a, gap, g = (26, 43, 1) if i % 2 == 0 else (43, 78, 3)
        n, rem = divmod(x+gap, a)
        assert rem == 0 and 0 < gap < 2*a and n % 2 and gcd(a, x) == 1
        assert q % (a*g) == 0 and gcd(x*n, gap) == g and x % B == 0
        q //= a*g
        assert q % B**3 == 0
        digits.append(n % B**3)
        x = (x*n//g) % q
    first = digits[::2]
    for i in range(m-6):
        assert (first[i]-2*first[i+3]+first[i+6]) % B**3 == 0
        assert vp(first[i]-2*first[i+1]+first[i+2], 3) == 3*e-2
    # Count all m-of-2m subset residues by cardinality DP, not sampled subsets.
    sets = [{0}]+[set() for _ in range(m)]
    for i, n in enumerate(digits):
        for j in range(min(i+1, m), 0, -1):
            sets[j].update((z+n) % D**3 for z in sets[j-1])
    result = len(sets[m])
    assert result == sum(1+2*a*(m-a) for a in range(m+1)) == (m**3+2*m+3)//3
    if m == 13:
        sums = [sum(I) for I in combinations(first, 6)]
        assert len({s % D**3 for s in sums}) == 43
        assert len({s % B**3 for s in sums}) == 307
    print("O turns, v3(B), middle quotient residues", m, e, result)


def switched():
    C = 7267
    for k, b in enumerate((3855159, 1113371775, 1279823121495), 1):
        rows = odd_rows(26, b, 2*k+2)
        assert [r[4] for r in rows] == [1, 3]*k+[3]
        X = rows[-1][1]
        # First 3 projected even digits from unreduced auxiliary rationals.
        z, choices = F(X), []
        for i in range(5):
            a, d, g = ((26, 43, 1), (43, 78, 3))[i % 2]
            w = (z+d)/a
            if not i % 2:
                choices.append(w.numerator)
            z *= w/g
        assert vp(choices[0]-2*choices[1]+choices[2], 3) == 2
        ns = [43*pow(C, (4**i-1)//3, X)*pow(2, -1, X) % X for i in range(13)]
        assert ns[:3] == [n % X for n in choices] and (ns[0]-2*ns[3]+ns[6]) % X
        assert len({sum(n for n, bit in zip(ns, bits) if bit) % X
                    for bits in product(range(2), repeat=13)}) == 8192
    for l in range(1, 101):
        assert 52*((4**(l+1)-4)//3-l) < 70*4**l
    for p in (7, 19, 23, 31, 59, 83, 107):
        assert p % 8 != 1 and (p-1) % 8 and gcd(p, C*43) == 1
        E = [pow(C, (4**i-1)//3, p) for i in range(20)]
        for i, j in combinations(range(20), 2):
            if E[i] == E[j]:
                assert pow(C, 4*(4**(j-i)-1), p) == 1
        for u in product(range(-2, 3), repeat=3):
            if not any(u):
                continue
            roots = [z for z in range(p) if sum(a*pow(C, (4**i-1)//3, p)*pow(z, 4**i, p)
                                                   for i, a in enumerate(u)) % p == 0]
            assert len(roots) <= 4**max(i for i, a in enumerate(u) if a)
    print("O switched models and period/root bounds checked")


A = (8, 11, 16, 13, 16, 11, 8, 13)
P = 1024*121*169


def local(p):
    # Brute force EVERY extension digit at a dividing row; keep even
    # the singular 11-candidate until an actual subsequent row rejects it.
    cap = p**(64 if p == 2 else 12)
    ops = []
    for i in range(32):
        a, c = A[i % 8], A[(i+1) % 8]
        d = gcd(a, cap)
        ops.append((c, d, pow(a//d, -1, cap)))

    def run(x, stop, record=None):
        for i in range(stop):
            c, d, inv = ops[i]
            if record is not None:
                record[i % 8].add(x % p)
            if (x+c) % d or (d > 1 and x % p == 0):
                return None
            x = (x*((x+c)//d)*inv) % cap
            if (p == 2 or c % p == 0) and x % p == 0:
                return None
        return x

    S, q = ([1], 2) if p == 2 else ([0], 1)
    levels = []
    for i, (_, d, _) in enumerate(ops):
        if d > 1:
            width = d//2 if p == 2 and i else d
            S = [x for z in S for x in range(z, q*width, q) if run(x, i+1) is not None]
            q *= width
        if i % 8 == 7:
            n = (i+1)//8
            assert all(run(x, i+1) is not None for x in S)
            expected = {2: (4*1024**n, 16**n//2), 11: (121**n, 8**n//2), 13: (169**n, 4**n)}
            assert (q, len(set(S))) == expected[p] and len(S) == len(set(S))
            levels.append((q, set(S)))
    for k, (r, prev) in enumerate(levels[:-1], 1):
        freq = Counter(run(x, 8*(4-k)) % r for x in S)
        assert set(freq) == prev and len(set(freq.values())) == 1
        assert Counter(x % r for x in S) == freq
    if p != 2:
        residues = [set() for _ in A]
        for x in S:
            run(x, 16, residues)
        possible = []
        for i, vals in enumerate(residues):
            pairs = [(x, y) for x, y in product(vals, repeat=2) if (x+y+A[(i+1) % 8]) % p == 0]
            assert all(x != y for x, y in pairs)
            if pairs:
                possible.append(i)
        assert possible == ([0, 2, 6] if p == 11 else [0, 4])
    return levels


def packet():
    ((m, dy), (n, el), (r, th)) = [a[-1] for a in map(local, (2, 11, 13))]
    # Work in the integer quotient z=x+m*k, not in a sum of three CRT idempotents.
    D, L, H = n*r, m*n*r, len(dy)*len(el)*len(th)
    assert L == 4*P**4 and H == 2**34
    inv = pow(m, -1, D)
    data = sorted(crt(a, b, n, r)*inv % D for a in el for b in th)
    rows = [(x, x*inv % D) for x in dy]

    def rank(t):
        j, z = divmod(t, D)
        return j*len(data)+bisect_left(data, z)

    def count(t):
        # upper exclusive and lower inclusive k cutoffs for -t <= x+mk <= t
        return sum(rank(c+(t-x)//m+1)-rank(c-((t+x)//m)) for x, c in rows)

    pos, neg = L, -L
    for x, c in rows:
        i = bisect_left(data, c)
        pos = min(pos, x+m*((data[i % len(data)]-c) % D))
        neg = max(neg, x+m*((data[i-1]-c) % D-D))
    assert (pos, neg) == (11928032086596799197, -23224642133449246323)
    assert all(z % q in E for z in (pos, neg) for q, E in ((m, dy), (n, el), (r, th)))
    N, Y, Q = 40, 2**20, 4*P**40
    X = Y-16
    B = Q//(8*X*X)
    assert F(121, 8)**15 < Y**3 <= F(121, 8)**16 and N-16 == 24
    assert count(2*Y) == count(pos-1) == 0 and count(pos) == 1
    radii = [pos*100**i for i in range(6)]
    assert 2*radii[-1] < L < 200*radii[-1]
    shells = [0]+[count(t) for t in radii[1:]]+[H]
    assert shells[1:-1] == [64, 5272, 533477, 53305686, 5329279575]
    bound = F(Q, B)**2*(F(16*H, L*L)+sum(F(b-a, t*t) for t, a, b in zip(radii, shells, shells[1:])))
    assert 35087 < 10**15*bound <= 35088
    print("P nearest", pos, neg, "shells", shells[1:-1], "ceil(10^15 bound)", -(-bound*10**15//1))
    # Independently perturb the nearest positive start, keeping 3 turns
    # at the next point. Use a forbidden child at every place.
    f = pos
    for i, a in enumerate(A):
        c = A[(i+1) % 8]
        assert gcd(f, 2*a) == 1 and (f+c) % (2*a) == a
        f *= (f+c)//a
        assert gcd(f, 2*c) == 1
    assert gcd(pos, L) == 1 and (f-pos) % pos**2 == 0
    h = next(i for i in range(1, P+1) if all((f+i*(L//P)*pos**2) % q not in E
                                               for q, E in ((m, dy), (n, el), (r, th))))
    err = h*(L//P)*pos**2
    assert err % (4*P**3) == 0 and 0 < err <= L*pos**2 and err*pos < f


def packet_edges():
    rates = (F(1, 64), F(8, 121), F(4, 169))
    for deaths in product(range(1, 8), repeat=3):
        inc = []
        for rate, first in zip(rates, deaths):
            w = [rate**(6-k)*(k < first) for k in range(2, 7)]
            inc.append([b-a for a, b in zip(w, w[1:])])
        total = sum(prod(w) for w in product(*inc))
        if min(deaths) == 7:
            assert all(prod(w) > 0 for w in product(*inc))
        else:
            assert abs(total) <= max(rates)**4
        assert total == prod(sum(v) for v in inc)
    assert 121**3*8**5 > 121**5
    assert prod(a**(128 >> i) for i, a in enumerate(A)) == 2**550*11**68*13**17
    assert 128*11+127*16+1 == 3441 < 255*16
    assert [F(2**k, 256) for k in (7, 6, 4)] == [F(1, 2), F(1, 4), F(1, 16)]
    for x, y, c in product(range(1, 32, 2), range(1, 32, 2), (8, 16)):
        assert (vp(x+y+c, 2) == 1 if x % 4 == y % 4 else vp(x-y, 2) == 1)
    for n in range(5, 21):
        H = 512**n//4
        j = 9*n-1
        assert 2**j == 2*H and H*512**4 < 4*P**n
        assert F(H, 512**(n-4)//4) == 512**4
        coeff = F(H, 4**4*2**(2*j))
        assert H*coeff**2*2**j == F(1, 8*4**8)
    for i in range(20000):
        r = isqrt(i-1)+1 if i else 0
        assert i <= r*r < (r+1)**2 < 2*i+10
        if r:
            assert 2*i+10-(r+1)**2 >= (r-3)**2+4
    for p in (2, 3, 5):
        q = p**5
        def move(x):
            if x % p == 0:
                return (x+p) % q
            if x % (p*p) == 1:
                return (x+p*p) % q
            return x
        assert len({move(x) for x in range(q)}) == q
        for level in (p**i for i in range(1, 6)):
            assert all(move(x) % level == move(x % level) % level for x in range(q))
        for a in range(q):
            if a % p**3:
                assert all(gcd(a+j*p**3, q) == gcd(a, q) for j in range(p*p))
    print("P signed layers, scales, Haar, marker and finite isometries checked")


def backward(bits, y, q):
    # Hensel via Newton on x^2-x=3y.  Derivative of an inverse / 3
    # is (2x-1)^(-1); compute without series truncation.
    slope = 1
    for i in reversed(bits):
        x, precision = i, 3
        while precision < q:
            precision = min(q, precision**2)
            x = (x-(x*x-x-3*y)*pow(2*x-1, -1, precision)) % precision
        assert (x*x-x-3*y) % q == 0
        slope = slope*pow(2*x-1, -1, q) % q
        y = x
    return y, slope


def geometry():
    q = 3**18
    for n in range(1, 8):
        words = list(product((0, 1), repeat=n))
        roots = [backward(w, 0, q)[0] for w in words]
        assert len({x % 3**n for x in roots}) == 2**n
        for w, a in zip(words, roots):
            d = backward(w, 0, q)[1]
            for y in (1, 3, 19, 27):
                z = backward(w, y, q)[0]
                assert vp(z-a, 3) == n+vp(y, 3)
                H = (z-a)//3**n * pow(d, -1, q) % (3**n)
                t, u = backward((1,)+w, 0, q)
                zz = backward((1,)+w, y, q)[0]
                assert (zz-t-3**(n+1)*u*H) % 3**(2*n+1) == 0
    for ell in range(5):
        for older in product(range(2), repeat=2):
            def ratio(y):
                a, b = [backward((older[i], 0, 0, 0, i)+(1,)*ell, y, q)[1] for i in range(2)]
                return a*pow(b, -1, q) % q
            samples = [ratio(y) for y in range(20)]
            for a, b in combinations(range(20), 2):
                assert vp(samples[a]-samples[b], 3) == 2+ell+vp(a-b, 3)
    # Constant width, delayed and partially split mixed examples under
    # a nonlinear isometry. Compare signed pair sums with conditional carries.
    types = [(1, (0, 1)), (2, (0, 3)), (2, (0, 1, 3))]
    for seq in product(types, repeat=4):
        widths, digits = zip(*seq)
        w = sum(widths)
        mod = 3**w
        raw = [sum(x*3**sum(widths[:i]) for i, x in enumerate(xs)) for xs in product(*digits)]
        ys = [(x+3*x*x) % mod for x in raw]
        cuts = [sum(widths[:i])+min(vp(b-a, 3) for a, b in combinations(ds, 2))
                for i, ds in enumerate(digits)]+[w]
        prob = F(1)
        for i, j in zip(cuts, cuts[1:]):
            laws = {}
            for x in ys:
                laws.setdefault(x % 3**i, Counter())[x//3**i % 3**(j-i)] += 1
            worst = F(0)
            for law in laws.values():
                assert len(set(law.values())) == 1 and len({a % 3 for a in law}) >= 2
                cc = Counter((x+y) % 3**(j-i) for x in law for y in law)
                worst = max(worst, F(sum(v*v for v in cc.values()), len(law)**4))
            prob *= worst   # Holder bounds even different laws and any carry.
        pairs = Counter((x+y) % mod for x in ys for y in ys)
        assert F(sum(c*c for c in pairs.values()), len(ys)**4) <= prob
    # Newton at y=1 witnesses exact content once divisibility is known.
    for g in range(1, 13):
        u = backward((0,)*(g+1), 1, q)[0]
        assert vp(u, 3) == g+1
        assert vp(u*u//3**(g+1)+3**(g+2), 3) == g+1
    for d in range(1, 6):
        nodes = [7+3**i for i in range(d+1)]
        assert sum(F((d+1)*x**d, prod(x-y for y in nodes if y != x)) for x in nodes) == d+1
    # Phi(x)=x^3: the exact order after a gap of length g follows
    # from its three Taylor coefficients at the center, since the
    # normalized inner series has an integral inverse.
    for g in range(1, 6):
        gaps = list(product((0, 1), repeat=g))
        tails = list(product((0, 1), repeat=4))
        centers = [backward(bits, 0, q)[0] for bits in gaps]
        losses = [min(2*g, 1+2*vp(z, 3), 1+g+vp(z, 3)) if z else 2*g for z in centers]
        full = [backward(bits+t, 0, q)[0] for bits in gaps for t in tails]
        for h in range(1, 2*g+1):
            bad = [i for i, loss in enumerate(losses) if loss >= h]
            assert all(3*full[i*len(tails)+j]**2 % 3**h == 0 for i in bad for j in range(len(tails)))
            assert len(bad)*len(tails) <= sum(3*z*z % 3**h == 0 for z in full)
    print("F inverse nodes, guarded ratios, 81 shifted trees, interpolation and worst word checked")


def phases():
    # Strip through f=z(z-1)/3 using binomial coefficients directly.
    for choices in product((-1, 0, 1), repeat=5):
        if not any(choices):
            continue
        poly = {}
        for b in choices+(0, 0):
            nxt = Counter({1: F(b)})
            for i, c in poly.items():
                for j in range(i+1):
                    nxt[i+j] += c*F(3*(-1)**(i-j)*comb(i, j), 3**i)
            def val(c):
                return vp(c.numerator, 3)-vp(c.denominator, 3)
            if poly:
                assert min(val(c) for k, c in nxt.items() if c and k >= 2) == min(
                    1+val(c)-i for i, c in poly.items())
            poly = {k: c for k, c in nxt.items() if c}
        assert min(map(val, poly.values())) < 0
    for ds in product((2, 3, 5), repeat=3):
        sets = [{k*prod(ds[:i]) for k in range(1, 15) if i == 3 or k % ds[i]}
                for i in range(4)]
        assert not any(a & b for a, b in combinations(sets, 2))
    for n in range(2, 10):
        for x in range(3**n):
            if x % 3 in (0, 1):
                y = x*(x-1)//3
                assert (x*x-x+3**n*x**3-3*y) % 3**n == 0
            if x % 3:
                assert pow(x, 2*3**(n-1), 3**n) == 1
    for n in range(2, 15):
        # Directly expand S_n about both roots. After subtracting the
        # constant, substitution of a series of order 1 preserves the jet.
        for c in (0, 1):
            coeff = [0]*(2*n)
            for j in range(n, 2*n):
                l = 2*n-1-j
                for a in range(j+1):
                    for b in range(l+1):
                        coeff[a+b] += (comb(2*n-1, j)*comb(j, a)*c**(j-a)
                                       *comb(l, b)*(1-c)**(l-b)*(-1)**b)
            assert coeff[:n] == [c]+[0]*(n-1)
            assert all((v*3**i) % 3**n == 0 for i, v in enumerate(coeff) if i)
    for p in (3, 5, 7):
        for t in range(p**3):
            for c, e, slope in [(0, 3, 1+p), (1, 2, -1)]:
                x = c+p**e*t
                assert (x*(x-1)*(x-1-p)-p**3*slope*t) % p**4 == 0
            for c, sign in [(0, -1), (p, 1)]:
                x = c+p*p*t
                assert x*(x-p)//p**3 == sign*t+p*t*t
    print("F strips, clustered degrees, resonances, jets and width controls checked")


def log_interval(x):
    a = (F(x)-1)/(F(x)+1)
    assert 0 < a < 1
    # geometric majorant of positive atanh tail
    lo = 2*sum(a**i/i for i in range(1, 160, 2))
    return lo, lo+2*a**161/(161*(1-a*a))


def dispersion():
    # Compute the reflected 66th moment as a cyclic convolution, no
    # binomial closed form.
    c = Counter({0: 1})
    for _ in range(33):
        c = Counter({x: sum(c[(x-y) % 169] for y in (0, 2, 13, 15)) for x in range(169)})
    moment = F(169*sum(v*v for v in c.values()), 4**66)
    assert moment == F(562385637059379684769356452933629117185, 2**128)
    a, b = log_interval(2)
    u, v = log_interval(13)
    s, t = log_interval(4/moment)
    lo, hi = s/(396*v), t/(396*u)
    assert b/u-3*lo/4 < F(269586, 10**6) < F(269602, 10**6) < (a/v-hi)/(1-hi)
    sides = set()
    for Q in (8, 9, 25, 49, 125):
        for d in range(1, Q+1):
            if Q % d:
                continue
            for R in range(2, 32):
                if gcd(Q, R) != 1:
                    continue
                u = F(d*R, Q)
                sides.add(u < 1)
                val = sum(min(1, u/min((d*a) % R, (-d*a) % R))**2 for a in range(1, R))
                assert val <= 6*u
                for J in (0, 1, R):
                    assert F(J, R)**2 <= J
    assert len(sides) == 2
    for K in range(2, 19):
        assert Counter((a-b) for a in range(K) for b in range(K)) == {
            i: K-abs(i) for i in range(1-K, K)}
    print("F dispersion both regimes; B* =", moment)


def applications():
    for v in range(40):
        for k in range(41):
            total = 0
            for j in range(41):
                total += (-1)**j*comb(k+j, k)*comb(v, k+j)
                assert (-1)**j*(total-int(v == k)) >= 0
                if v > k and j < v-k:
                    assert total == comb(v, k)*(-1)**j*comb(v-k-1, j)
            assert total == (v == k)
    # A common endpoint with different local extra precision: ternary
    # delayed split at the last step, ordinary quinary splits throughout.
    def tree(p, widths):
        out = [()]
        q = 1
        for e in reversed(widths):
            h = p**(e-1)
            new = []
            for row in out:
                y = row[0] if row else 0
                for a in (0, h):
                    roots = [x for x in range(a, q*p**e, p**e)
                             if (x*(x-h)-y*p*h*h) % (q*p*h*h) == 0]
                    assert len(roots) == 1
                    new.append((roots[0],)+row)
            out = new
            q *= p**e
        return out
    # endpoint 3, last observation 2, terminal precision one digit
    events = Counter()
    for z, w in product(tree(3, [1, 1, 2, 1]), tree(5, [1]*4)):
        hits = 0
        for j in range(3):
            q, r = 3**(5-j), 5**(4-j)
            x = crt(z[j], w[j], q, r)
            assert x % q == z[j] and x % r == w[j]
            hits += 3*((x+j+1) % (q*r)) < q*r
        events[hits] += 1
    assert sum(events.values()) == 256 and len(events) > 1
    for k in range(1, 6):
        for mask in product((0, 1), repeat=k):
            q = 5**k
            def passes(x):
                for t in mask:
                    a = x*(x-1)*(1+5*t*x)
                    if a % 5:
                        return False
                    x = a//5
                return True
            S = {x for x in range(q) if passes(x)}
            assert len(S) == 2**k and {0, 1} <= S
            assert all(passes(x-q) == (x in S) for x in range(q))
            for x in (0, 1):
                lifts = [y*(y-1)*(1+5*mask[0]*y)//5 % q for y in range(x, 5*q, 5)]
                assert len(set(lifts)) == q
    # Noncoprime obstruction from the actual ternary tree.
    S = {x for x in range(3**6) if ternary(x, 6)}
    assert len(S) == 64 and {x % 3 for x in S} == {0, 1}
    print("F G linked CRT histogram", sorted(events.items()), "H schedules", 62)


def ternary(x, k):
    for _ in range(k):
        if x % 3 == 2:
            return False
        x = x*(x-1)//3
    return True


def manuscript():
    t = (Path(__file__).resolve().parents[1]/'r4-F'/'paper_draft.tex').read_text(encoding='utf8')
    assert t.rstrip().endswith("\\end{thebibliography}\n\\end{document}")
    keys = re.findall(r'\\bibitem\{([^}]+)\}', t)
    assert len(keys) == len(set(keys)) == 11 and set(keys) == set(re.findall(r'\\cite\{([^}]+)\}', t))
    assert re.findall(r'\\tag\{(\d+)\}', t) == [str(i) for i in range(1, 11)]
    stack = []
    for action, name in re.findall(r'\\(begin|end)\{([^}]+)\}', t):
        if action == 'begin':
            stack.append(name)
        else:
            assert stack.pop() == name
    assert not stack and t.count(r'\[') == t.count(r'\]')
    depth = 0
    for c in re.sub(r'\\[{}]', '', t):
        depth += (c == '{')-(c == '}')
        assert depth >= 0
    assert depth == 0 and t.count('$') % 2 == 0
    print("F TeX structural check:", len(t.splitlines()), "lines;", len(keys), "citations; clean end")


if __name__ == '__main__':
    square()
    clock()
    for args in ((7, 2), (13, 2), (20, 3), (32, 4)):
        turns(*args)
    switched()
    packet_edges()
    packet()
    geometry()
    phases()
    dispersion()
    applications()
    manuscript()
    print("[EXACT COMPUTATION] R4-RT independent checks passed")
