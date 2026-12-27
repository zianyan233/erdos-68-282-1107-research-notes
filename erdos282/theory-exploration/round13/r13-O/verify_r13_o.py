# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""R13-O: exact finite checks, not a test of any infinite assertion."""
from bisect import bisect_left
from fractions import Fraction as F
from itertools import combinations
from math import gcd, prod

if not __debug__:
    raise RuntimeError("run with assertions enabled")

O = (8, 11, 16, 13, 16, 11, 8, 13)
SEED = 24292165005
DISKS = {0: (4, 11), 4: (6, 9)}
A = 1024 * 121


def row(i):
    return O[i % 8], O[(i + 1) % 8]


def val(x, p):
    assert x
    e = 0
    while x % p == 0:
        x //= p
        e += 1
    return e


def charts():
    for p, j, expect in ((11, 0, (2, 9)), (11, 2, (4, 5)),
                         (11, 6, (1, 3, 6, 8)), (13, 0, DISKS[0]), (13, 4, DISKS[4])):
        simple, other, slopes = [], [], []
        for x in range(1, p):
            b, d = x, 1
            for i in range(j, j + 4):
                a, r = row(i)
                d = d * (2*b+r) % p
                if a == p:
                    if b and (b+r) % p == 0:
                        (simple if d else other).append(x)
                        if d:
                            slopes.append(d)
                    break
                d = d * pow(a, -1, p) % p
                b = b * (b+r) * pow(a, -1, p) % p
        assert tuple(simple) == expect
        assert other == ([10] if (p, j) == (11, 6) else [])
        if p == 13:
            assert slopes == ([12, 1] if j == 0 else [2, 11])
    for x in range(10, 121, 11):
        assert forward(11, 6, 10, 11)(x) == 7
    for j in (1, 3, 5, 7):
        a, R = row(j)
        c = row(j+1)[1]
        assert [x for x in range(1, R, 2) if not (x*(x+R)-a*(R-c)) % (2*R)] == (
            [1, 7] if R == 8 else [7, 9])


def forward(p, start, stop, target_mod):
    # Reserve every lost divisor digit; no modular inversion of a nonunit.
    ops = []
    m = target_mod
    for i in reversed(range(start, stop)):
        a, r = row(i)
        div = p**val(a, p)
        m *= div
        ops.append((r, pow(a//div, -1, m), m, div))
    ops.reverse()

    def run(x):
        x %= m
        for r, inv, mod, div in ops:
            x = x*(x+r)*inv % mod
            assert x % div == 0
            x //= div
        return x
    return run


def extend(values, m, p, index, want, factor):
    # Input classes at the next block.  All lifts modulo m*factor tested.
    f = forward(p, 0, index, factor * (2 if p == 2 else 1))
    out = []
    for b in values:
        xs = [b+k*m for k in range(factor)]
        ys = [f(x) for x in xs]
        assert len(set(ys)) == factor
        out.extend(x for x, y in zip(xs, ys) if y in want)
    assert len(out) == len(want)*len(values)
    return out, m * factor


def least(lists):
    m = prod(mod for _, mod in lists)
    pieces = []
    for vals, mod in lists:
        unit = (m//mod) * pow(m//mod, -1, mod)
        pieces.append([x*unit % m for x in vals])
    left, mid, right = pieces
    left.sort()
    left.append(left[0]+m)
    best = m+25
    for y in mid:
        for z in right:
            t = (25-y-z) % m
            best = min(best, 25+left[bisect_left(left, t)]-t)
    assert all(best % mod in vals for vals, mod in lists)
    return best


def replay(b, rows):
    # CRT-sized divisibility test for actual reduced ordinary rows.
    m = 286 * prod(row(i)[0] for i in range(rows))
    assert b > 24
    trace = []
    for i in range(rows):
        a, r = row(i)
        b %= m
        assert gcd(b, 286) == 1 and (b+r) % a == 0
        n = (b+r)//a
        assert gcd(n, 286) == 1
        trace.append((b % 13, b % 11, b % 16, n % 13))
        b *= n
        m //= a
    return trace


def minima():
    two, el, th = ([13], 16), ([2, 9], 11), ([0], 1)
    ans = []
    for k in range(4):
        for i, fac, want in [(1, 8, (7, 9)), (3, 8, (7, 9)),
                             (5, 4, (1, 7)), (7, 4, (1, 7))]:
            two = extend(*two, 2, 8*k+i, want, fac)
        for i, want in [(2, (4, 5)), (6, (1, 3, 6, 8))]:
            el = extend(*el, 11, 8*k+i, want, 11)
        for i in (0, 4):
            th = extend(*th, 13, 8*k+i, DISKS[i], 13)
        L = k + 1
        assert (two[1], el[1], th[1]) == (2**(4+10*L), 11**(1+2*L), 169**L)
        assert [len(t[0]) for t in (two, el, th)] == [16**L, 2*8**L, 4**L]
        b = least((two, el, th))
        replay(b, 8*L)
        ans.append(b)
    print("guarded minima (1..4 laps):", ans)
    return ans


def forks():
    # Evaluate all 13-adic parents to depth 12 rather than just sign products.
    roots = [0]
    first = [[6, 3, 5, 4, 2, 1], [3, 5, 4, 2, 1, 6]]
    joint = [[1, 6, 3, 5, 4, 2], [6, 3, 5, 4, 2, 1]]
    assert A % 13 == 1
    for j in range(12):
        f = forward(13, 0, 4*j, 13)
        nxt = []
        for x in roots:
            m = 13**j
            ys = [f(x+t*m) for t in range(13)]
            assert len(set(ys)) == 13
            t, u = [ys.index(w) for w in DISKS[4*(j % 2)]]
            for L, table in ((1, first), (176*A**(j+1), joint)):
                gap = (t-u)*pow(L, -1, 13) % 13
                assert min(gap, 13-gap) == table[j % 2][j//2]
            nxt.extend((x+t*m, x+u*m))
        roots = nxt
    M = 176*A*13**3
    images = [forward(13, 0, 12, 13)(SEED+t*M) for t in range(13)]
    assert [(t, y) for t, y in enumerate(images) if y in DISKS[4]] == [(0, 6), (10, 9)]
    assert SEED < M and 2*SEED > M
    replay(SEED+10*M, 8)
    print("13 forks:", len(roots)-1, "parents; C2 fourth-symbol step:", M, "lifts 0,10")


def c2():
    b = SEED
    prefix = [b]
    for i in range(16):
        a, r = row(i)
        n = (b+a-1)//a
        n += 1-n % 2
        assert b > 3*a and gcd(a, b) == 1 and b % 2
        assert a*n-b == r and gcd(r, b*n) == 1
        if i < 15:
            assert gcd(n, 286) == 1
        else:
            assert n % 121 == 110 and gcd(n, 26) == 1
            assert a*(n//11) != b+r
        b *= n
        prefix.append(b)
    assert b.bit_length() == 2043003 and b % 11 == 0
    assert [x % 13 for x in prefix[::4]] == [4, 6, 11, 6, 12]
    # A centered 13-only entry cannot yet be SEED; joint one-lap cannot either.
    assert 2*SEED > 13**4 and 2*SEED > 176*A*169
    print("C2: n15 mod 121 = 110; b16 bits:", b.bit_length(), "b16 mod 13:", b % 13)
    return prefix


def lap(x, i, s, m):
    for t in range(i, i+8*s):
        a, r = row(t)
        x = x*(x+r)*pow(a, -1, m) % m
    return x


def quotients(bs):
    for i in range(8):
        assert sum((F(*row(t)) for t in range(i, i+8)), F()) == F(2439, 286)
    # Exact Q at eight successive cuts, including the reflected factor.
    q = []
    for i in range(8):
        b = bs[i]
        z, rem = divmod(bs[i+8]-b, b*b)
        assert not rem and 1+b*z == prod(bs[t+1]//bs[t] for t in range(i, i+8))
        q.append(z)
        if i:
            a, r = row(i-1)
            n = bs[i]//bs[i-1]
            assert z*a*n*n == q[i-1]*(bs[i+7]+bs[i-1]+r)
    assert (bs[16]-bs[0]) % (bs[0]**2) == 0
    # Full high-digit differences on one lap of the two-prime pair and 13.
    for p, loss in [(2, 10), (11, 2), (13, 2)]:
        b = bs[0]
        for e in (loss+7, loss+12):
            for u in (1, p+1):
                x = b+u*p**e
                y = F(x)
                for t in range(8):
                    a, r = row(t)
                    y = y*(y+r)/a
                diff = (y-x)/(x*x)-q[0]
                assert val(diff.numerator, p)-val(diff.denominator, p) == e-loss
    # For p <= 97 omit singular/critical reductions only as needed to test
    # the reflection identities. None of the period-4 hits avoid critical cycles.
    counts = [0]*4
    for p in [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]:
        for i in range(8):
            a, r = row(i)
            for b in range(1, p):
                z = (-b-r) % p
                if not z or z == b:
                    continue
                b1 = b*(b+r)*pow(a, -1, p) % p
                for s in (1, 2, 3, 4):
                    y = lap(b, i, s, p)
                    assert y == lap(z, i, s, p)
                    q0 = (y-b)*pow(b*b, -1, p) % p
                    q1 = (lap(b1, i+1, s, p)-b1)*pow(b1*b1, -1, p) % p
                    T = a*(y-z)*pow(z*z, -1, p) % p
                    assert q0*T % p == q1
                    if T or any(lap(z, i, d, p) == z for d in range(1, s)):
                        continue
                    assert all(lap(b1, i+1, d, p) != b1 for d in range(1, s))
                    assert lap(b1, i+1, s, p) == b1 and q0
                    counts[s-1] += 1
    assert min(counts) > 0

    # Clean four-lap cycle: the state includes the row phase.
    p, z = 157, 31
    a, r = row(0)
    b = (-z-r) % p
    b1 = b*(b+r)*pow(a, -1, p) % p
    assert b != z and b1 == z*(z+r)*pow(a, -1, p) % p
    x = z
    orbit = set()
    for t in range(32):
        c, u = row(t)
        assert x and (2*x+u) % p
        orbit.add((t % 8, x))
        x = x*(x+u)*pow(c, -1, p) % p
    assert x == z and len(orbit) == 32 and (0, b) not in orbit
    for x, i in ((z, 0), (b1, 1)):
        assert all(lap(x, i, d, p) != x for d in (1, 2, 3))
        assert lap(x, i, 4, p) == x

    # Lift the reflected pair together, keeping z fixed.
    for m in (p, p**2):
        bm = (-z-r) % m
        x1 = bm*(bm+r)*pow(a, -1, m) % m
        assert x1 % p == b1 and x1 == z*(z+r)*pow(a, -1, m) % m
        y = lap(z, 0, 4, m)
        assert y == lap(bm, 0, 4, m)
        delta = lap(x1, 1, 4, m)-x1
        q0 = (y-bm)*pow(bm*bm, -1, m) % m
        T = a*(y-z)*pow(z*z, -1, m) % m
        assert q0 % p and delta % m == x1*x1*q0*T % m
        if m == p**2:
            f = val(y-z, p)
            assert f == val(T, p) == val(delta, p) == 1

    print("quotients: 8 cuts, 2 laps at entry; reflected periods 1..4:", counts)


def capture():
    # Same guarded (2,11) prefix as the two-lap minimum, different 13 outcome.
    L = 176*A*A
    base = 63081551245
    q = []
    for t in (0, 134):
        x = y = base+t*L
        for i in range(8):
            a, r = row(i)
            assert gcd(y, 22) == 1
            y, rem = divmod(y*(y+r), a)
            assert not rem
        q.append(F(y-x, x*x))
    assert base+134*L == 362129395029389 and val(base+134*L, 13) == 3
    assert [z.denominator for z in q] == [1, 13]
    assert q[1].numerator % 13 == 3
    times = []
    for y in range(1, 13):
        count = 0
        while y and count < 13:
            y = y*(1+16*y) % 13
            y = y*(1+8*y) % 13
            count += 1
        assert y == 0
        times.append(count)
    # Work in y=b/(13a) to avoid nonunit division.
    for i in range(8):
        for h in (1, 2, 4):
            for u in range(1, 13):
                for s in (1, 2, 13, 26, 169):
                    m = 13**(2*h+val(s, 13)+2)
                    y = x = u*13**h
                    for t in range(i, i+8*s):
                        a, r = row(t)
                        c = a if r == 13 else 13*a*pow(r, -1, m)
                        y = y*(1+c*y) % m
                    assert val(y-x, 13) == 2*h+val(s, 13)
    print("capture at w=1: laps to zero mod 13:", times)


def pilot():
    def word(b, u):
        a = list(O)
        a[2] = 16*pow(2, 60*u, 197) % 197
        hits = []
        for j, c in enumerate(a):
            r = a[(j+1) % 8]
            if (2*b+r) % 197 == 0:
                hits.append(j)
            assert b and (b+r) % 197
            b = b*(b+r)*pow(c, -1, 197) % 197
        return b, hits
    assert 2*93+11 == 197
    assert word(93, 0) == (165, [0])
    assert word(165, 0) == (195, [])
    assert word(195, 17) == (195, [])
    assert word(195, 13) == (165, [])
    for wait in (0, 1, 7, 1000):
        b = 165
        for step, u in enumerate([0]+[17]*wait+[13], 1):
            b, hits = word(b, u)
            assert not hits and (b == 165) == (step == wait+2)
    print("197 high-word switch: 93 -> 165 -> 195; hold 17, return 13")


def additive():
    pairs = 0
    for a, b in ((572, 6310610131), (26, 3677), (8, SEED), (83, 1000001),
                 (179, 1000033), (107, 12839)):
        cuts = []
        assert gcd(a, b) == 1
        for _ in range(7):
            if a == 1:
                break
            n = (b+a-1)//a
            n += 1-n % 2
            r = a*n-b
            g = gcd(r, b*n)
            assert 0 < r < 2*a and g == gcd(r, b*b) and n*n % g == 0
            D = 2*b+r
            cuts.append((a, b, n, r, g, D))
            a, b = r//g, b*n//g
            assert gcd(a, b) == 1 and b % 2
        for t, (a, b, n, r, g, D) in enumerate(cuts[:-1]):
            c, u, v, z, _, _ = cuts[t+1]
            assert a*(n*n//g)+z == c*(v+n)
            assert D*D == r*r+4*a*g*u
            assert (2*a*g*z-r*r) % a != 0
            U, V = -r*r, 4*a*g
            for aa, bb, nn, rr, gg, DD in cuts[t+1:]:
                assert (V*bb-U) % (D*D) == 0
                assert (U+rr*V) % gcd(D*D, nn) == 0
                assert (2*U+rr*V) % gcd(D*D, DD) == 0
                U, V = U*(U+rr*V), aa*gg*V*V
        slots = [(j, x, k) for j, (a, b, n, r, g, D) in enumerate(cuts)
                 for x, k in [(n, F(a)), (D, F(1, 2))]]
        for (i, X, k), (j, Y, l) in combinations(slots, 2):
            c = F(1)
            for a, b, n, r, g, D in cuts[i:j]:
                c = c*c/(a*g)
            ratio = l*Y/(c*(k*X)**(2**(j-i)))
            assert ratio != 1
            if cuts[i][1] > 1000*cuts[i][0]*2**(j-i):
                assert abs(ratio-1)*cuts[i][1] < 32*cuts[i][0]*2**(j-i)
            pairs += 1
        # Every surviving prime is dominant at only one slot.
        total = prod(x for _, x, _ in slots)
        dominant = [x//gcd(x, total//x) for _, x, _ in slots]
        assert all(gcd(x, y) == 1 for x, y in combinations(dominant, 2))
    print("additive slot comparisons:", pairs)


if __name__ == "__main__":
    charts()
    assert minima() == [5767181, 63081551245, 2237777364276621, 27241900084549248349]
    assert 27241900084549248349 > 2**64
    forks()
    quotients(c2())
    capture()
    pilot()
    additive()
    print("[EXACT COMPUTATION] R13-O PASS (finite checks only)")
