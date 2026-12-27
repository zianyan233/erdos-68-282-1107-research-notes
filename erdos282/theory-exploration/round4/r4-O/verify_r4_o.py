# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""[EXACT COMPUTATION] Finite controls for the joint additive clock."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd, isqrt, lcm

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def trace(a, b):
    rows = []
    prev = 3
    for _ in range(32):
        assert b > 3*a > 0 and b % 2 and gcd(a, b) == 1
        n = ((b+a-1)//a) | 1
        d = a*n-b
        assert n > prev and 0 <= d < 2*a and n % 2
        if d == 0:
            assert a == 1 and n == b and Q(a, b)-Q(1, n) == 0
            return rows, n
        g = gcd(d, b*n)
        assert g == gcd(d, b*b) and g % 2
        rows.append((a, b, n, d, g))
        a, b, prev = d//g, b*n//g, n
    raise AssertionError("unexpected length")


def support(seq, M, J, D, cover, r, repeats=False):
    # seq: (choice, integral phase rank, integral clock rank)
    t = len(seq)
    full, low_mod = M**3, D**3
    assert full == J**3*low_mod
    counts = Counter()
    groups = {}
    inverse = {}
    gen = combinations_with_replacement if repeats else combinations
    for I in gen(range(t), r):
        key = tuple(sum(seq[i][j] for i in I) for j in (1, 2))
        n = sum(seq[i][0] for i in I) % full
        counts[n] += 1
        low = n % low_mod
        if key not in groups:
            groups[key] = (low, set())
        base, fiber = groups[key]
        assert base == low
        fiber.add(n)
        assert len(fiber) <= J**3
        if cover:
            assert inverse.setdefault(low, key) == key
    assert sum(counts.values())**2 <= len(counts)*sum(c*c for c in counts.values())
    assert len(counts) <= sum(len(f) for _, f in groups.values()) <= J**3*len(groups)
    return len(groups), len(counts)


def audit(pair):
    rows, last = pair
    count = strict = loss = 0
    for k, (a, b, *_rest) in enumerate(rows):
        M, G, Fpast = 1, 1, 1
        for h in range(k, -1, -1):
            M = lcm(M, rows[h][1])
            if h < k:
                G *= rows[h][4]
                Fpast = lcm(Fpast, rows[h][4])
                assert G*a < (1 << (k-h))*rows[h][0]
            R = M//b
            assert G % (R*R) == 0
            loss += int(R > 1)
            # Check all cohorts' loss laws; enumerate spectra for both extremes.
            if h not in (0, k):
                continue
            for end in range(k+1, len(rows)+1):
                block = rows[k:end]
                t = len(block)
                H = lcm(*(z[0] for z in block))
                L = lcm(*(z[3] for z in block[:-1]))
                F = lcm(*(z[4] for z in block[:-1]))
                j = gcd(b, F)
                D, J = b//j, R*j
                assert M == D*J and lcm(Fpast, F) % J == 0
                seq, W = [], 0
                dc = D**3
                for i, (aa, bb, n, d, g) in enumerate(block):
                    assert gcd(aa, D) == 1
                    # Cancel only the nonunit part of the clock denominator.
                    v = b*b*W
                    z = gcd(v, L)
                    assert gcd(L//z, D) == 1
                    assert ((a*bb-b*aa)*a*(L//z)-aa*(v//z)) % dc == 0
                    seq.append((n, d*(H//aa), W))
                    if i+1 < t:
                        W += aa*(L//d)
                T = (1 << t)*a
                assert H <= T**t and L <= T**(t-1) and j <= T
                assert W <= (t-1)*T**(t-1)
                A = max(z[0] for z in rows[h:end])
                assert J.bit_length() <= 4*A+1 and L.bit_length() <= 4*A+1
                assert H.bit_length() <= 2*A+1 and W <= t*A*L
                cover = D*D > 2*t*H and D > j*j*t*W
                if t >= 2 and b > 2*t*T**(t+3):
                    assert cover
                    assert len({n % dc for n, _, _ in seq}) == t
                    strict += 1
                if t >= 2:
                    P, S = support(seq, M, J, D, cover, 2, True)
                    phases = len({z[1] for z in seq})
                    assert S <= J**3*P <= J**3*comb(phases+1, 2)*(2*W+1)
                r = t//2
                if t <= 9:
                    P, S = support(seq, M, J, D, cover, r)
                    assert S <= J**3*P <= J**3*(2*r*H+1)*(r*W+1)
                    if S == comb(t, r):
                        assert (1 << t) <= 12*t**4*A*H*L*J**3
                        assert (1 << t)**2 <= (12*t**4*A*H*L*gcd(b, F)**3)**2*G**3
                count += 1
    assert all(z[2] > sum(q[2] for q in rows[:i]) for i, z in enumerate(rows)
               if rows[0][2] >= 7)
    assert last == rows[-1][1]*rows[-1][2]//rows[-1][4]
    return count, strict, loss


def shadow(a, b, cut):
    original = trace(a, b)
    rows, _ = original
    coords = [(u, v) for u, v, *_ in rows[:cut+1]]
    t, B = coords[-1]
    assert t == 2
    m = 8*3**4*5*11*13*29*41*43
    step = 2*m*lcm(*(v for _, v in coords))
    U, tail = 1, []
    for _ in range(t):
        h = 1+step*U*U
        assert h % 2 and gcd(h, U*B) == 1
        tail.append(B*h*h)
        U *= h
    delta = Q(t, B)-sum(Q(1, n) for n in tail)
    y = Q(a, b)-delta
    shift = U*U*delta/m
    assert y > 0 and 0 < delta < Q(2, cut+2) and U % m == 1
    assert shift.denominator == 1 and gcd(shift.numerator, U) == 1
    changed = trace(y.numerator, y.denominator)
    other, stop = changed
    for i, (u, v) in enumerate(coords):
        w, z = other[i][:2]
        assert Q(u, v)-Q(w, z) == delta and z == v*U**2
        assert (w-u) % m == (z-v) % m == 0
        if i < cut:
            assert other[i][2::2] == rows[i][2::2]
    assert [z[2] for z in other[cut:]]+[stop] == tail
    assert original[0][0][1] != other[0][1]
    return audit(original), audit(changed)


def tower(m):
    digits = [9**(1 << i) for i in range(m+1)]
    B = digits[-1]
    a = sum(B//n for n in digits)
    assert a % 3 == 1 and 9*a > B
    pair = trace(a, B)
    rows, last = pair
    assert [z[2] for z in rows]+[last] == digits
    assert all(b == B and n == g for _, b, n, _, g in rows)
    return audit(pair)


def diagonal_turns():
    # A witness only: pin enough digits of the returning quadratic roots.
    b, mod = 27, 36
    for p, x in ((13, 113), (43, 123)):
        q = p*p
        for _ in range(16):
            choices = [v for v in range(x, q*p, q)
                       if ((v+43)**2+2028) % (q*p*(13 if p == 13 else 1)) == 0]
            assert len(choices) == 1
            x, q = choices[0], q*p
        b += mod*((x-b)*pow(mod, -1, q) % q)
        mod *= q
    assert b > 130
    # Two initial turns computed literally; then carry all old cubes together.
    old = [b]
    for _ in range(2):
        for a, d, g in ((26, 43, 1), (43, 78, 3)):
            n, r = divmod(b+d, a)
            assert not r and n % 2 and gcd(b*n, d) == g
            b = b*n//g
            old.append(b)
    M = lcm(*old)
    assert M == b and b % 9 == 0
    mod = M**3 * 2 * 26 * (26*43*3)**13
    v, ns = b, []
    for _ in range(13):
        for a, d, g in ((26, 43, 1), (43, 78, 3)):
            n, r = divmod(v+d, a)
            assert not r and n % 2 and gcd(v, a) == 1
            if a == 26:
                ns.append(n % M**3)
            assert v*n % g == mod % (a*g) == 0
            mod //= a*g
            v = (v*n//g) % mod
            assert gcd(v, d//g) == 1
    assert mod == 52*M**3
    seq = [(n, 0, i) for i, n in enumerate(ns)]
    assert len(set(ns)) == 13
    assert all(M**3 % z**3 == 0 for z in old)
    assert all((ns[i]-ns[0]) % (M//3)**3 == i*(ns[1]-ns[0]) % (M//3)**3
               for i in range(13))
    p, s = support(seq, M, 3, M//3, True, 6)
    assert p == 43 and s <= 27*43 < comb(13, 6)
    for i in range(7):
        assert (ns[i]-2*ns[i+3]+ns[i+6]) % M**3 == 0
        assert (ns[i]-2*ns[i+1]+ns[i+2]) % (M**3//9) == 0
        assert (ns[i]-2*ns[i+1]+ns[i+2]) % (M**3//3) != 0
    print("diagonal: 13 even slots, 1716 six-sets; ranks/full residues", p, s)


C = 43*13**2


def model(K, b, prime, birth, period):
    real = trace(26, b)
    rows, _ = real
    assert [z[0] for z in rows] == [26, 43]*K+[26]
    assert [z[4] for z in rows] == [1, 3]*K+[3]
    print("exit", K, audit(real))
    B = rows[-1][1]
    assert B % 13 == 10 and B % 43 == 1 and B % 9 == 0
    if K >= 2:
        assert B % 5 == 0
    z, E, X = Q(B), 1, B
    even = []
    for i in range(5):
        a, d, g, c = (26, 43, 1, 13) if not i % 2 else (43, 78, 3, 43)
        q = (z+d)/a
        N = q.numerator
        assert q.denominator == c*E and c*(X+d*E) == a*N
        assert gcd(X, a) == 1 and gcd(a*N-X, X*N) == g
        assert N % g == 0 and gcd(N//g, X) == 1
        assert gcd(X*N, 559) == 1 and X < 2*N < 4*X
        if not i:
            assert a*N-X == 12*B+559
            if K >= 2:
                assert (a*N % 5, (B+d) % 5) == (4, 3)
        if not i % 2:
            even.append(N)
        z, E, X = z*q/g, c*E**2, X*(N//g)
        assert (z.numerator, z.denominator) == (X, E)
    delta2 = even[0]-2*even[1]+even[2]
    assert delta2 % 9 == 0 and delta2 % 27 != 0
    # A window beginning two genuine turns before the splice.
    if K >= 2:
        old = rows[-5][1]
        crossed = rows[-5][2]-2*rows[-3][2]+even[0]
        assert (26*crossed-516) % old == 0 and crossed % (old//3)**3
    # All following even digits mod B, independently of the rational replay.
    e, ns = 1, []
    for _ in range(13):
        ns.append(43*e*pow(2, -1, B) % B)
        e = C*pow(e, 4, B) % B
    assert ns[:3] == [n % B for n in even]
    assert (2*(ns[0]-2*ns[1]+ns[2])-43*(1-2*C+C**5)) % B == 0
    assert (2*(ns[0]-2*ns[3]+ns[6])-43*(1-2*C**21+C**1365)) % B == 0
    assert (ns[0]-2*ns[1]+ns[2]) % (B//3)
    assert (ns[0]-2*ns[3]+ns[6]) % B
    sums = {0}
    for n in ns:
        sums |= {(s+n) % B for s in sums}
    assert len(sums) == 2**13 and comb(13, 6) > 27*43
    assert all(sum(c*n for c, n in zip(coefs, ns)) % B
               for coefs in product(range(-2, 3), repeat=7) if any(coefs))
    print("switch", K, "bits", B.bit_length(), "binary sums", len(sums))
    if not prime:
        return
    p = prime
    assert all(p % q for q in range(2, isqrt(p)+1)) and p % 8 != 1
    x, e = B % p, 1
    for i in range(birth+1):
        assert x
        y = x*(x+43*e)*pow(2, -1, p) % p
        x = y*(y+1014*e*e)*pow(3, -1, p) % p
        e = C*pow(e, 4, p) % p
    assert x == 0
    orbit = []
    for i in range(period):
        assert C*e**3 % p == pow(C, pow(4, birth+1+i, p-1), p)
        orbit.append(e)
        e = C*pow(e, 4, p) % p
    assert len(set(orbit)) == period and e == orbit[0]
    # Check the polynomial test against direct pair-sum counting over one period.
    bad = 0
    for i, y in enumerate(orbit):
        block = [orbit[(i+j) % period] for j in range(4)]
        terms = [pow(C, (4**j-1)//3, p)*pow(y, 4**j, p) % p for j in range(4)]
        assert terms == block
        bad += len({(u+v) % p for u, v in combinations_with_replacement(block, 2)}) < 10
    assert bad < period
    # With this installed prime the distinct-argument bound can also be
    # checked one polynomial at a time over all starts of the period.
    for coefs in product(range(-2, 3), repeat=2):
        if any(coefs):
            hits = sum((coefs[0]*y+coefs[1]*C*pow(y, 4, p)) % p == 0 for y in orbit)
            assert hits <= (4 if coefs[1] else 1)
    for d in range(1, min(32, period)):
        assert pow(C, 4*(4**d-1), p) != 1
    # A repeated E forces the cubed-coordinate identity (not conversely).
    assert pow(C, 4*(4**period-1), p) == 1
    print("old prime/birth/period/non-Sidon starts", p, birth, period, bad)


def elementary():
    for n in range(1, 300):
        z = lcm(*range(1, n+1))
        assert z <= 4**n and (lcm(*range(1, (n+1)//2+1))*comb(n, n//2)) % z == 0
    assert C % 8 == 3 and C < 2**13 and C % 9 == 4
    for w in range(4, 27, 9):
        assert pow(w, 4, 9) == 4 and (1-2*w+w**5) % 27 == 18
    for e in range(1, 27, 3):
        for x in (0, 9, 18):
            n = (x+43*e)*pow(2, -1, 27) % 27
            f = (x*n+1014*e*e)//3
            assert n % 3 == f % 3 == 2 and (x*n*f-x) % 27 == 0
    for x in range(1, 16, 2):
        n = (x+43*3)//2
        f = (x*n+1014*3**2)*pow(3, -1, 8) % 8
        assert (n % 8, f) != (1, 1)
    for L in range(1, 16):
        assert sum(52*(4**d-1) for d in range(1, L+1)) < 70*4**L
    for m in range(2, 25):
        assert 5**m*4**(m-1) < 20**m
    assert [z[2] for z in trace(2, 15)[0]] == [9] and trace(2, 15)[1] == 45


def main():
    elementary()
    for m in range(1, 7):
        signatures = {
            (a, sum(first) + sum(second))
            for a in range(m + 1)
            for first in combinations(range(m), a)
            for second in combinations(range(m), m - a)
        }
        assert len(signatures) == sum(2 * a * (m - a) + 1 for a in range(m + 1)) == (m**3 + 2 * m + 3) // 3
    for a, b, heads, fees in (
        (395, 3719, [395,626,1033,1712,1117,2078,2587,5024,2927,1018,283,2],
         [1,1,1,3,1,1,1,3,5,7,25,1]),
        (19636, 373095, [19636,13087,6274,731,452,157,58,31,2],
         [3,3,9,3,3,3,3,15,3])):
        pair = trace(a, b)
        assert [z[0] for z in pair[0]] == heads and [z[4] for z in pair[0]] == fees
        print("cascade", a, "windows/R3/loss", audit(pair))
    for args in ((26, 22149592695, 6), (157, 1137, 7)):
        print("shadow", args, shadow(*args))
    for m in (1, 2, 5, 9):
        print("tower", m, tower(m))
    diagonal_turns()
    model(1, 3855159, 0, 0, 0)
    model(2, 1113371775, 5683, 18, 1419)
    model(3, 1279823121495, 3119, 15, 779)
    print("[EXACT COMPUTATION] PASS")


if __name__ == "__main__":
    main()
