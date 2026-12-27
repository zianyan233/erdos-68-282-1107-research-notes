# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent finite falsifiers and controls. No filesystem access or project imports."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, gcd, lcm, prod, isqrt

if not __debug__:
    raise SystemExit("assertions must be enabled")


def val(x, p):
    assert x
    i = 0
    while not x % p:
        x //= p
        i += 1
    return i


def rem(x, m):
    return x.numerator * pow(x.denominator, -1, m) % m


def dot(a, b):
    assert len(a) == len(b)
    return sum(x*y for x, y in zip(a, b))


def det(rows):
    if not rows:
        return 1
    a = [list(map(Q, r)) for r in rows]
    d = 1
    for i in range(len(a)):
        if not a[i][i]:
            k = next((k for k in range(i+1, len(a)) if a[k][i]), None)
            if k is None:
                return 0
            a[i], a[k] = a[k], a[i]
            d = -d
        d *= a[i][i]
        for k in range(i+1, len(a)):
            c = a[k][i]/a[i][i]
            a[k] = [x-c*y for x, y in zip(a[k], a[i])]
    return d


def coefficients(cs, degree):
    # Append clock maps by direct squaring, also check the closed forms.
    poly = [0, 1] + [0]*(degree-1)
    L = []
    alpha = beta = gamma = sq = 0
    for c in cs:
        assert poly[1:5] == [1, alpha, beta, gamma]
        assert all(t >= 0 for t in poly)
        L.append(poly)
        gamma += c*(alpha**2+2*beta)
        alpha += c
        sq += c*c
        beta = alpha**2-sq
        nxt = poly[:]
        for j in range(1, degree):
            for k in range(1, degree-j+1):
                nxt[j+k] += c*poly[j]*poly[k]
        poly = nxt
    return list(zip(*L))


def histories():
    for c in product((Q(2, 3), Q(7, 5)), repeat=6):
        A = coefficients(c, 6)
        B = coefficients([3*x for x in c], 6)
        for k in range(1, 7):
            assert tuple(3**(k-1)*x for x in A[k]) == B[k]
            for ix in combinations(range(6), k):
                assert det([[A[j][i] for j in range(1, k+1)] for i in ix]) > 0
    # Independent signed cofactors on actual reduced paths, including erased 3.
    tests = lost = overlap = 0
    for a, b in [(6, 43), (17, 339), (395, 3719), (157, 1137)]:
        initial = b
        rows = []
        for _ in range(6):
            n = b//a+1
            n += 1-n%2
            gap = a*n-b
            assert 0 < gap < 2*a
            fee = gcd(b*n, gap)
            rows.append((a, b, n, gap, fee))
            a, b = gap//fee, b*n//fee
        aa, bb, nn, dd, gg = zip(*rows[1:])
        B = bb[0]
        j = gcd(B, lcm(*gg[:-1]))
        D = B//j
        M = lcm(initial, B)
        lost += M > B
        overlap += gcd(j, D) > 1
        s = [Q(x, y) for x, y in zip(dd, aa)]
        A = coefficients([1/x for x in s], 16)
        for r in (3, 4):
            tests0 = [s]+A[1:r]
            for ix in combinations(range(5), r+1):
                w = [0]*5
                for z, i in enumerate(ix):
                    w[i] = (-1)**z*det([[v[k] for k in ix if k != i] for v in tests0])
                den = lcm(*(x.denominator for x in w))
                w = [int(x*den) for x in w]
                if not dot(w, A[r]):
                    continue
                w = [x//gcd(*w) for x in w]
                assert not any(dot(w, row) for row in tests0)
                S = dot(w, nn)
                T = [dot(w, A[k])*Q(j, aa[0])**k for k in range(r, 17)]
                value = sum(x*D**k for k, x in enumerate(T))
                assert S == D**r*value and value.denominator == 1
                assert gcd(int(value), D) == gcd(T[0].numerator, D)
                assert not int(value) % gcd(j, D**j)
                E = lcm(*(x.denominator for x in T))
                for mod in (M**4, (M//D)**r, 27, 35):
                    res = sum(int(x*E)*pow(D, k, E*mod) for k, x in enumerate(T)) % (E*mod)
                    assert res == E*(int(value) % mod)
                for h in range(1, 7):
                    assert rem(value-sum(x*D**k for k, x in enumerate(T[:h])), D**h) == 0
                tests += 1
    assert lost and overlap and tests
    print("O minors 4032; leading-grade and cleared-history cases", tests, "lost/shared", lost, overlap)


def overlap_attack():
    # The actual six suffix integers are shared at both cuts. No inverse solver.
    B, Z = 98911, 99225
    W = B+1
    P = coefficients([1]*6, 32)
    outer = coefficients([1]*7, 6)
    future = []
    b = B*Z
    for i in range(6):
        assert b == sum(P[k][i]*(B*Z)**k for k in range(33))
        future.append(b+1)
        b *= future[-1]

    def diff(n):
        return [(-1)**(n-i)*comb(n, i) if i <= n else 0 for i in range(6)]

    def plus(v, a, u):
        return [x+a*y for x, y in zip(v, u)]

    for N, c in [(5, 49140), (6, 87882108)]:
        probes = [plus(diff(2), c, diff(3)), plus(diff(5), B, diff(N-2))]
        ts = []
        for v, w in zip((3, N-1), probes):
            assert gcd(*w) == 1 and not any(dot(w, P[k]) for k in range(1, v))
            ts.append(abs(dot(w, P[v])))
            total = dot(w, future)
            for cols, ww, base in ((outer, [0]+w, B), (P, w, B*Z)):
                pred = sum(dot(ww, cols[k])*base**k for k in range(1, N))
                assert (total-pred) % base**N == 0
            assert sum(dot(w, P[k])*B**(k-v)*(Z**k-W**k)
                       for k in range(v, N)) % B**(N-v) == 0
        assert ts == [2, (6 if N == 5 else 24)*B]
        K = prod(ts)
        K2 = K*ts[0]*3
        bad = K2*(Z-W)
        assert not K*(Z-W) % B and 0 < bad < B*B
        assert not K*bad % (B*B)
        print("O REFUTED N", N, "K2*delta", bad, "<", B*B, "corrected residue", K*bad % (B*B))
    # Long disjoint pairs. Check H and coefficients at small offsets, then
    # evaluate the finite-difference formulas exactly at large offsets.
    for i in range(3):
        w = [0]*6
        w[i:i+4] = [1, -1, -1, 1]
        assert [dot(w, P[k]) for k in (1, 2, 3, 4)] == [0, 0, 4, 12*i+8]
    B, z, i = 1398307, 1182, 2795430
    W, Z = B+1, B+z
    for j in (i, i+2*B):
        assert (4*(Z**3-W**3)+B*(12*j+8)*(Z**4-W**4)) % (B*B) == 0
    assert 0 < 4*24*B*4*3*(z-1) < B*B
    # Independent scan of (4), including nonunits, arbitrary common loss.
    count = 0
    for B, d, Z, (r, m, N), t, u in product(range(2, 19), range(1, 5), range(1, 33),
            [(3, 4, 5), (3, 5, 6), (4, 5, 6)], (1, 2, 3), (1, 3)):
        W = B+d
        if Z == W:
            continue
        for ell in {1, gcd(B, 6)}:
            A = ell**N
            if any(A*(lead*(Z**v-W**v)+sum((-B)**(j-v)*(Z**j-W**j)
                    for j in range(v+1, N))) % B**(N-v) for v, lead in ((r, t), (m, u))):
                continue
            K = A*t*u*d**(r if m == r+1 else 5)
            assert K*(Z-W) % B == 0
            assert K*K*A*t*r*d**(r-1)*(Z-W) % (B*B) == 0
            count += 1
    print("O disjoint edge test and corrected nontrivial (4) scans", count)


labels = [(26, 43, 1), (43, 78, 3)]


def clean(n):
    for p in (2, 3, 13, 43):
        while n % p == 0:
            n //= p
    return n


def carries():
    roots = lambda b: (b+43)**2+2028
    for seed in (1279823121495, 798826915100096307):
        b = seed
        ns, bs = [], []
        for a, d, g in labels*3:
            n, left = divmod(b+d, a)
            assert not left and n%2 and gcd(d, b*n) == g and gcd(a, b) == 1
            ns.append(n)
            bs.append(b)
            b = b*n//g
        C = []
        for i in range(3):
            a, d, _ = labels[i%2]
            x, y = Q(bs[i], a), Q(bs[i+2], a)
            u = Q(a, d)
            v = (y-x)/x**2
            z = Q(dot([1, -1, -1, 1], ns[i:i+4]), (bs[i]//3)**3)
            assert z.denominator == 1 and z == Q(3, a)**3*u*v*(2+x*v)
            C.append(int(z))
            nxt = labels[1-i%2][0]
            assert v*(1+u*(x+y))/(1+u*x)**2 == Q((bs[i+3]-bs[i+1])*nxt, bs[i+1]**2)
            if not i%2:
                R = roots(bs[i])
                assert v*3354 == R == 676*(ns[i]**2+3)
                assert val(R, 2) == 4 and R%3 and gcd(clean(R), bs[i]) == gcd(3877, bs[i])
        if seed == 1279823121495:
            assert C[0]%7 == 0 and C[0]%5 == 4
        assert clean(gcd(*C[:2])) == clean(gcd(*C)) == clean(roots(seed))
    # Check local exceptional drops without assumptions on a global path.
    for p, h in [(13, 4), (43, 2)]:
        roots_mod = [0]
        for j in range(1, h+4):
            roots_mod = [b+k*p**(j-1) for b in roots_mod for k in range(p)
                         if not roots(b+k*p**(j-1)) % p**j]
            assert roots_mod
            if j >= h:
                for b in roots_mod:
                    nxt = b+Q(b*b*roots(b), 676*129)
                    r = roots(nxt)
                    assert val(r.numerator, p)-val(r.denominator, p) == val(roots(b), p)-1
    cases = Counter()
    for p in range(5, 400):
        if 559%p == 0 or any(not p%q for q in range(2, isqrt(p)+1)):
            continue
        u, w = rem(Q(26, 43), p), rem(Q(43, 78), p)
        for x in range(p):
            v = (u+w*(1+u*x)**2) % p
            if v*(2+x*v) % p:
                continue
            y = x+x*x*v
            assert (1+u*x) % p
            f = x+u*x*x
            vn = (w+u*(1+w*f)**2) % p
            assert (vn*(2+f*vn) % p == 0) == (v == 0)
            assert (vn*(1+u*x)**2-v*(1+u*(x+y))) % p == 0
            cases[v == 0] += 1
    assert all(cases[t] for t in (True, False))
    print("O persistent / rejected prime roots", cases[True], cases[False])


def pseudo():
    # Use parity, turn and the invariant two-step difference to interpolate.
    B = 9*5**64
    bs, ns, us = [], [], []
    cs = [Q(a, d) for a, d, _ in labels*4]
    for i, (a, d, g) in enumerate(labels*4):
        us.append(B//(bs[-1] if bs else 9))
        assert gcd(us[-1], prod(us[:-1])) == 1
        bs.append(B)
        cond = [(1, 2), (rem(Q(B+d, a), 3**10), 3**10)]
        if i < 2:
            cond.append((i+1, 5))
        for h in range(i-1):
            l = i-h
            if l == 2:
                cond.append((ns[h], us[h]**2))
                continue
            P = coefficients(cs[h:i+1], 4)
            def interp(v):
                return v[l%2]+(l//2)*(v[2]-v[0])
            x = Q(bs[h], labels[h%2][0])
            y = interp(ns[h:])+sum((P[k][l]-interp(P[k]))*x**k for k in (3, 4))
            cond.append((rem(y, us[h]**5), us[h]**5))
        M = prod(m for _, m in cond)
        n = sum(r*(M//m)*pow(M//m, -1, m) for r, m in cond) % M
        L = B//isqrt(isqrt(isqrt(isqrt(B))))
        n += ((B+L-a*n-1)//(a*M)+1)*M
        while a*n < B+2*L:
            if (gcd(n//g, B*559*3877) == 1 and
                (i < 1 or gcd(n-ns[-1], us[-2]) == 1) and
                (i < 2 or gcd((n-ns[-2])//us[-3]**2, us[-3]) == 1)):
                break
            n += M
        assert L <= a*n-B < 2*L and gcd(a*n-B, n*B) == g and n%2
        assert val(B, 3) == 2 and gcd(B, 559*3877*a) == 1
        ns.append(n)
        B = B*n//g
    for k, b in enumerate(bs[:-2]):
        n = ns[k:]
        p = b//9
        assert gcd(n[1]-n[0], p) == 1
        assert gcd(n[2]-n[0], p**3) == p*p
        P = coefficients(cs[k:], 4)
        for j in range(3, len(n)):
            def defect(v):
                return v[j]-v[j%2]-(j//2)*(v[2]-v[0])
            assert defect(n) % (b//3)**3 == 0
            assert all(not defect(v) for v in (P[1], P[2], cs[k:]))
            x = Q(b, labels[k%2][0])
            assert not rem(defect(n)-sum(defect(P[m])*x**m for m in (3, 4)), us[k]**5)
        for r in range(1, len(n)):
            pairs = {((sum(i%2 for i in I), sum(i//2 for i in I)),
                      sum(n[i] for i in I) % (b//3)**3) for I in combinations(range(len(n)), r)}
            assert len(pairs) == len(dict(pairs)) == len({y for _, y in pairs})
    assert val(ns[0]-2*ns[2]+ns[4], 3) == 4
    # Continue the true local transport to check 7-turn spacing at 3.
    n3, b = [], bs[0]
    for a, d, g in labels*7:
        n = rem(Q(b+d, a), 3**10)
        n3.append(n)
        b = b*n//g % 3**10
    assert n3[:8] == [n % 3**10 for n in ns]
    assert not (n3[0]-2*n3[6]+n3[12]) % 729
    S = dot([1, -1, -1, 1], ns[1:5])
    lead = 2*cs[1]*(cs[0]+cs[1])
    for j in (0, 1):
        diff = S-lead*Q(bs[j], labels[j][0])**3
        assert (rem(diff, 5**193) == 0) == (j == 0)
    print("O pseudo 8 rows, all subset sizes, reanchor fails at 5^193")


def markov():
    # Unequal-width delayed split at 2, affine only: tests metric/probability
    # steps, not automatic separation. Both letters have the same low bit.
    def precision(w):
        return 2*len(w)+sum(w)

    def image(w):
        x = 0
        for b in reversed(w):
            x = 2*b+2**(2+b)*(1+2*b)*x
        return x

    def law(w, last=0, start=0):
        a = Q(1)
        for i, b in enumerate(w, start):
            p = Q(1+(i+last)%4, 5)
            a *= p if b else 1-p
            last = b
        return a

    def stop(w, n):
        return next(j for j in range(len(w)+1) if precision(w[:j]) >= n)

    def energy(mu):
        sums = Counter()
        for x, a in mu.items():
            for y, b in mu.items():
                sums[(x+y)%128] += a*b
        return 128*sum(z*z for z in sums.values())

    reveals = defaultdict(Counter)
    mu, by = Counter(), defaultdict(Counter)
    direct, split = Counter(), Counter()
    positions = set()
    for w in product(range(2), repeat=9):
        a = law(w)
        x = image(w)
        mu[x%128] += a
        by[precision(w[:4])][x%128] += a
        h = stop(w, 4)
        u = precision(w[:h])
        j = h+stop(w[h:], 18-u-4)
        U, V, Y = w[:h], w[h:j], w[j:]
        assert 4 <= u <= 6 and 14 <= precision(w[:j]) <= 16
        fact = law(U)*law(V, U[-1], h)*law(Y, V[-1], j)
        assert fact == a
        for d in range(10):
            direct[d, precision(w[:d]), x%256] += a
            if d <= h:
                T = precision(U[:d])
            elif d <= j:
                T = u+precision(V[:d-h])
            else:
                T = u+precision(V)+precision(Y[:d-j])
            positions.add((d > h)+(d > j))
            split[d, T, x%256] += fact
        # Successful strings 001,011 share both endpoints; adjacent slots.
        slots = [w[i:i+3] for i in (0, 3, 6)]
        key = tuple(None if t[0] == 0 and t[2] == 1 else t for t in slots)
        reveals[key][w] = a
    assert sum(mu.values()) == 1 and direct == split and positions == {0, 1, 2}
    assert all(energy(v) < energy(mu) for v in by.values())
    beta = Q(1, 5)
    bound = Q(0)
    actual, conditional = Counter(), Q(0)
    for key, part in reveals.items():
        S = key.count(None)
        mass = sum(part.values())
        bound += mass*(1-beta**3/2)**S
        assert len(part) == 2**S
        restricted = Counter()
        for w, a in part.items():
            prob = 1
            for j, t in enumerate(key):
                if t is None:
                    r = sum(b for v, b in part.items() if v[3*j+1] == w[3*j+1])/mass
                    assert r >= beta**3/2
                    prob *= r
            assert prob == a/mass
            if precision(w[:8]) == 20 and stop(w, 19) == 8 and w[7] == 0:
                k = image(w[:8])%16
                actual[k] += a
                restricted[k] += a
        conditional += sum(v*v for v in restricted.values())/mass
    assert bound <= (1-beta**6)**3
    assert 0 < sum(x*x for x in actual.values()) <= conditional
    # Deleting a total constraint by *normalizing* instead would be false.
    point = by[8]
    assert energy({k: a/sum(point.values()) for k, a in point.items()}) > energy(mu)
    print("F Markov 512 paths; reveal classes", len(reveals), "three total positions, energy trap")


def graphs():
    for p in (2, 3, 5):
        for x in range(p**4):
            ok = not (x*(x-1)*(x-p-1)) % p**3
            assert ok == (x%p**3 == 0 or x%p**2 in (1, p+1))
        for center, width in [(0, 3), (1, 2), (1+p, 2)]:
            vals = set()
            for z in range(p**3):
                x = center+p**width*z
                v, r = divmod(x*(x-1)*(x-p-1), p**3)
                assert not r
                vals.add(v%p**3)
            assert len(vals) == p**3
        # Delayed split plus a rational pole outside. f=x(x-p)/p^3/(1+px).
        # Q=p^2*P(f), P(y)=p^4*y^2+p*y. Q=R^2+R, R=x(x-p)/(1+px).
        R = [0, -p]+[(1+p*p)*(-p)**(j-2) for j in range(2, 17)]
        C = [r+sum(R[i]*R[j-i] for i in range(j+1)) for j, r in enumerate(R)]
        assert C[1] == -p and C[2]%p == 1
        assert sum(c*p**i for i, c in enumerate(C)) % p**14 == 0
        for center in (0, p):
            ys = set()
            for t in range(p**4):
                x = center+p*p*t
                y = Q(x*(x-p), p**3*(1+p*x))
                ys.add(rem(y, p**4))
                assert not rem(dot(C, [x**i for i in range(len(C))])-p*p*(p**4*y*y+p*y), p**9)
            assert len(ys) == p**4
        for widths in product((1, 2, 3), repeat=4):
            t = [sum(widths[j:]) for j in (0, 2, 4)]
            for n in ([18, 8, 1], [i+j for i, j in zip(t, [5, 3, 7])]):
                R0 = max(j-i for j, i in zip(n, t))
                o = [R0+i-j for i, j in zip(t, n)]
                assert min(o) == 0 and o[0]-o[1] == sum(widths[:2])+n[1]-n[0]
    # Full support matters: (x^2-x+3^n*x^3)-3*f(x) is null mod 3^n.
    for x in range(81):
        if x%3 != 2:
            f = x*(x-1)//3
            assert not (x*x-x+81*x**3-3*f)%81
    L = lambda z: z+3*z*z
    for z in range(-12, 13):
        assert L(-Q(1, 3)-z) == L(z)
    M = 3**6
    H = {L(z)%M: z for z in range(M)}
    for x in range(M):
        for v in [3*H[x], -1-3*H[x]]:
            assert (v+v*v-3*x) % (3*M) == 0 and H[L(v)%M] == v%M
    vals = set()
    for w in product((-1, 1), repeat=6):
        y = 0
        for s in w[::-1]:
            y = 3*s*y+(s-1)//2
        assert (2*y+1+2*sum(3**j*prod(w[:j+1]) for j in range(6)))%M == 0
        vals.add(y%M)
    assert len(vals) == 64
    print("F three branches including p=2, delayed rational stripping, alignment and switch")


def boxes():
    for n in range(1, 13):
        for k in range(n+1):
            part = 0
            for j in range(n-k+1):
                part += (-1)**j*comb(j+k, k)*comb(n, j+k)
                assert (-1)**j*(part-int(k == n)) >= 0
            assert part == int(k == n)
    for N in range(2, 18):
        times = [j*j for j in range(N)]
        end = times[-1]+1
        for h, t in enumerate(times):
            assert end-t >= 1+N-1-h
        for d in (2, 3, 5):
            assert sum(Q(1, d**(2+j)) for j in range(N)) == (1-Q(1, d**N))/(d*(d-1))
    for m in (3, 7, 15, 25, 45):
        for i in range(-5, 19):
            start = Q(i, 13)
            length = Q(7, 15)
            count = sum((Q(x, m)-start)%1 < length for x in range(m))
            assert abs(count-m*length) <= 1
    # Bounded random last grids; perfectly dependent earlier count.
    law = Counter()
    for u, v in product((1, 2), repeat=2):
        m = 3**(u+1)*5**(v+1)
        for x in range(m):
            law[Q(x, m)] += Q(1, 4*m)
    center, rho = max(law.items(), key=lambda item: item[1])
    U = {x: int(x == center)*2+int(x > Q(1, 2)) for x in law}
    assert rho*len(law) >= 1 and sum(law.values()) == 1
    assert sum(a*(min(U[x]+int(x == center), 4)-min(U[x], 4)) for x, a in law.items()) >= rho/2
    print("F endpoint, rounding, Bonferroni, bounded CRT-grid atom", rho)


def waring():
    # Boolean cyclic convolutions, with no assumption on the number of units.
    tested = 0
    for p, u in [(2, 2), (2, 3), (2, 4), (3, 1), (3, 2), (5, 1), (7, 1)]:
        q = p**u
        for m, a in product((2, 3, 4, 5, 6, 8, 9), (-1, 1, 1+2*p)):
            g = q*a
            P = q*p**val(m, p)
            special = p == m == 2
            assert (q**m >= q*P) == (not special)
            k = P+(q//2 if special else q)-2
            M = q*P
            A = {pow((g-1)*(b+c*g+d*g*g), m, M) for b, c, d in product((0, 1), repeat=3)}
            bits, mask = 1, (1 << M)-1
            for j in range(k):
                assert bits != mask
                old = bits
                for x in A:
                    bits |= ((old << x) | (old >> (M-x))) & mask
            assert bits == mask
            for n in range(1, 7):
                assert pow(g-1, m, p**n)
                for z in (1, 1-g, 1+g+g*g):
                    assert val((z+g**n)**m-z**m, p) == n*u+val(m, p)
            tested += 1
    for q in (4, 8, 16):
        k = 2*q+q//2-2
        for a in range(1, 2*q, 2):
            g = a*q
            for r in range(q//2-1, q-1):
                seen = set()
                for parity in (0, 1):
                    S = [s for s in range(q-1-r, k-r+1) if s%2 == parity]
                    assert len(S) >= 3*q//4 and r+len(S) >= q
                    for s in S:
                        assert r+s >= q-1
                        for b in range(r+1):
                            units = [1+g]*b+[1]*(r-b)
                            base = sum(t*t for t in units)+s*g*g
                            for j in range(r+1):
                                seen.add(base % (2*q**3))
                                if j < r:
                                    jump = (units[j]+g*g)**2-units[j]**2
                                    assert (jump-2*g*g) % (2*q**3) == 0
                                    base += jump
                assert seen == set(range(r, 2*q**3, 2*q))
                for N in (3, 4, 6):
                    span = {0}
                    for j in range(q-1):
                        w = 1 if j < r else g
                        z = w*(1+sum(g**t for t in range(1, N-(0 if j < r else 2)) if (t+j)%2))
                        delta, residue = divmod((z+w*g**(N if j < r else N-2))**2-z*z, 2*q**N)
                        assert not residue and delta%2
                        span |= {(x+delta)%q for x in span}
                    assert len(span) == q
        print("F dyadic q", q, "all odd multipliers mod 2q; minimum", k)
    print("F obstruction-modulus exact minima", tested)


def fan():
    # a=1-1/q. Enumerate scaled inverse permutations, not Newton lifting.
    for p, e in ((3, 1), (3, 2), (5, 2)):
        q = p**e
        assert [z for z in range(q) if not (z*z-1)%q] == [1, q-1]
        assert gcd(q-2, p) == 1
        for c in (-1, 1):
            ys = set()
            for z in range(p**4):
                x = c+q*z
                y = Q((q-1)*x*x+1, q*x)
                assert not rem(y-c-(q-2)*z, p)
                ys.add(rem(y, p**4))
            assert len(ys) == p**4
    q = 9
    def inverse(c, j):
        m = q**j
        return {rem(Q(8*x*x+1, q*x), m): x for x in (c+q*t for t in range(m))}
    tree = {(): 0}
    for j in range(3):
        inv = {c: inverse(c, j) for c in (-1, 1)}
        tree = {(c,)+w: inv[c][y%q**j] for c in inv for w, y in tree.items()}
        assert len({x % q**(j+1) for x in tree.values()}) == 2**(j+1)
    for j in (1, 2):
        for w in product((-1, 1), repeat=j):
            same = [v for t, v in tree.items() if t[:j] == w]
            assert all((v-same[0])%q**j == 0 for v in same)
            assert len({((v-same[0])//q**j)%q for v in same}) == 2
    # Distinct outputs, finite-depth density at a deliberately large k.
    m = q**3
    count = [1]+[0]*(m-1)
    outputs = set()
    for j in range(1, 129):
        A = [(j+x+3*j*x*x)%m for x in tree.values()]
        assert len(set(A)) == 8
        outputs.add(tuple(A))
        count = [sum(count[(y-x)%m] for x in A) for y in range(m)]
    assert len(outputs) == 128
    assert 2*m*min(count) >= 8**128 and 2*m*max(count) <= 3*8**128
    print("F Fan-Liao 8 words, 128 distinct outputs mod 729, e=1 scaled only")


def scalar():
    f = lambda b: 2*b**3+3*b*b-9*b-9
    a, b = Q(19621719960101, 10**13), Q(19621719960102, 10**13)
    assert f(a) < 0 < f(b) and Q(37, 1000) < 2-b < 2-a < Q(39, 1000)
    for x in (a, b, Q(49, 25), Q(2)):
        l, h = 3/x, 1+2*x/3
        assert h == x+1-1/l and h*l == l+2
        assert (x-l-1/h)*x*(3+2*x) == f(x)
        assert x*x > 4*x/(x+1) and 2*x > 4/(x+1)**2
    g, G, d = Q('1.49'), Q('3.1'), Q(1, 200)
    assert 1+d < g+1/G and G+1/g < 4-d
    assert 2+d-1/G < 1/(2+d-g)
    H, L = Q('2.32'), Q('1.56')
    assert 3-d-1/g > H and 2-d-1/H > L
    cap = (L+1)/(H*L-1)+Q('2.1')/(H*L)**4
    assert cap < Q('0.99')
    # Propagate a sharper scalar envelope for all 2048 strings even before
    # forbidding LL. Each upper g bound allows the next test to be possible.
    feasible = 0
    for ks in product((2, 3), repeat=11):
        lo, hi, w = g, G, Q('2.1')
        for k in ks:
            lo, hi = max(g, k-d-1/lo), min(G, k+d-1/hi)
            if lo > hi:
                break
            w = min(Q('2.1'), (1+w)/lo)
            if w < Q('0.99'):
                break
        else:
            feasible += 1
    assert feasible == 0
    print("X 2048 strings eliminated; geometric cap", cap)


def square():
    def read(x, n):
        # Least available by the literal inequality, with an explicit used set.
        used = set()
        while x and len(used) < n:
            t = isqrt(x.denominator//x.numerator)
            while t in used or x*t*t < 1:
                t += 1
            used.add(t)
            x -= Q(1, t*t)
        return sorted(used), x
    assert read(Q(1, 2), 4)[0][:3] == [2, 3, 4]
    for k in range(1, 15):
        r = Q(k, 25)
        u, tail = read(r, 6)
        assert read(r+1, 7) == ([1]+u, tail)
    seq = [2, 3]
    for _ in range(8):
        a, b = seq[-2:]
        c, r = divmod(1+b**3, a)
        assert r == 0 and gcd(b, c) == 1
        if a >= 14:
            assert a**5 < b*b and (a+2)**9 < a**10 < b**4
        seq.append(c)
    stops = set()
    for bits in product((1, 2), repeat=7):
        word = [t for a, e in zip(seq[2:], bits) for t in (a*a, (a+e)**3)]
        s = Q()
        for x in reversed(word):
            assert s <= Q(1, x*x*(x-1)) < Q(1, (x-1)**2)-Q(1, x*x)
            s += Q(1, x*x)
        assert read(s, 15) == (word, 0) and s < Q(1, 4)
        assert s not in stops
        stops.add(s)
        # Translate a quadratic by the prefix. Test height and clearing cost.
        n, m = s.numerator, s.denominator
        assert m <= prod(x*x for x in word)
        assert max(m*m, 2*m*n, abs(n*n-2*m*m)) <= 2*m*m
    print("X distinct exact 14-root stops", len(stops), "and quadratic translations")


def cones():
    cnt = 0
    for ds in product((2, 3, 5), repeat=7):
        if any(ds[i:i+3] == (2, 2, 2) for i in range(5)):
            continue
        for order in (ds, ds[::-1]):
            e = [(1, 0), (0, 1)]
            for d in order:
                e.append(tuple(d*x-y for x, y in zip(e[-1], e[-2])))
            for v, w in zip(e, e[1:]):
                assert det((v, w)) == 1
            for a, b in e:
                assert abs(a)+abs(b) <= 6*(a+Q(4, 3)*b)
            P = [b for _, b in e]
            assert all(4*b <= 3*c for b, c in zip(P, P[1:]))
            # Moving monomials up to individual degree 4 cannot tie here.
            assert min(P[-2:]) > 4 and gcd(*P[-2:]) == 1
            assert len({a*P[-2]+b*P[-1] for a, b in product(range(5), repeat=2)}) == 25
            cnt += 1
    # At row 1 a shifted marker collides with another pole; before
    # specializing, verify the t-order collisions separately.
    for z0 in (0, 1, -2):
        for j in range(1, 15):
            z = z0+Q(1, j)
            assert (z-z0)**4*sum(1/(c*(z-z0)**2)**2 for c in (-1, 2, -3)) == Q(49, 36)
            t = Q(1, j)
            assert t*t*((1/t)**2+(-1/(3*t))**2) == Q(10, 9)
    # Trace of a translated quadratic: mean root changes by S, not by 2S.
    for x, y in product(range(2, 7), repeat=2):
        new = (y, Q(1+y**3, x))
        assert (Q(1+new[0]**3, new[1]), new[0]) == (x, y)
        S = Q(1, x*x)+Q(1, (x+y)**2)
        A = sum(new)
        assert -(A-2*S)/2 == S-A/2
    print("X oriented cones", cnt, "colliding poles and normalized traces")


if __name__ == "__main__":
    histories()
    overlap_attack()
    carries()
    pseudo()
    markov()
    graphs()
    boxes()
    waring()
    fan()
    scalar()
    square()
    cones()
    print("[EXACT COMPUTATION] controls and counterexamples reproduced")
