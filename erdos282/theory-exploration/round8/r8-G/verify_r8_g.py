# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""R8-G. Exact arithmetic only. Run with python3 -B (assertions on)."""
from collections import Counter, defaultdict, deque
from functools import lru_cache
from math import gcd

if not __debug__:
    raise RuntimeError("Do not disable assertions")

W = ((1, 3, 1), (3, 5, 5), (1, 2, 2), (1, 1, 1),
     (1, 6, 2), (3, 7, 1), (7, 37, 37))
V = ((2, 7, 1), (7, 34, 1), (34, 109, 1), (109, 261, 9),
     (29, 93, 31), (3, 10, 10)) + W[4:]
PAU = tuple((i, i + 1, 7 if i == 6 else 1) for i in range(1, 7))
ODD = (8, 11, 16, 13, 16, 11, 8, 13)
Q = 23310
Z = 9620
ROOTS = (0, 3, 8, 12, 22, 26, 31, 34)


def entry(b):
    return (b % 7 == 2 and b % 9 in (7, 8) and b % 5 in (0, 2)
            and b % 37 in ROOTS)


def vp(n, p):
    assert n
    j = 0
    while n % p == 0:
        j += 1
        n //= p
    return j


def direct(m, b, steps, a=5, d=7):
    rows, labels = [], []
    for _ in range(steps):
        if not m:
            break
        assert gcd(m, b) == gcd(b, d) == 1
        n = (b + m - 1) // m
        n += (a - n) % d
        while n in labels:
            n += d
        assert not labels or n > labels[-1]
        labels.append(n)
        r = m*n - b
        g = gcd(r, b*n)
        rows.append((m, r, g))
        m, b = r//g, b*n//g
    return tuple(rows), labels, m, b


def chart(word, start, step):
    # Dense integer coefficients in ascending order.
    b = [start, step]
    assert start > 7 * word[0][0]
    for i, (m, r, g) in enumerate(word):
        nxt = word[i+1][0] if i+1 < len(word) else 1
        assert r == g*nxt and 0 < r < 7*m and gcd(m, r) == 1
        assert (b[0]+r-5*m) % (7*m) == 0 and gcd(b[0], 7*m) == 1
        assert all(c % (7*m) == 0 for c in b[1:])
        n = [(b[0]+r)//m] + [c//m for c in b[1:]]
        prod = [0]*(2*len(b)-1)
        for j, c in enumerate(b):
            for k, x in enumerate(n):
                prod[j+k] += c*x
        assert all(c % g == 0 for c in prod)
        b = [c//g for c in prod]
    assert len(b) == 2**len(word)+1 and b[-1] > 0
    assert b[0] % Q == Z and all(c % Q == 0 for c in b[1:])
    return b[0]


def arrow(a, d, word, p, point, dest):
    z, h = point
    for m, r, g in word:
        l = vp(m*d, p)
        assert h >= l and (z+r-m*a) % p**l == 0
        assert not l or z % p
        e = vp(m*g, p)
        h += min(h, vp(2*z+r, p)) - e
        assert h >= 0 and z*(z+r) % p**e == 0
        u = m*g//p**e
        z = z*(z+r)//p**e * pow(u, -1, p**h) % p**h
    y, k = dest
    assert h >= k and (z-y) % p**k == 0
    return z, h


def check_positive():
    good = [b for b in range(1, Q+1) if entry(b)]
    assert good[:32] == [b-11655 for b in good[32:]] and len(good) == 64
    assert min(good) == 142 and Z in good
    assert all(any(entry(b) != entry(b+11655//p) for b in good)
               for p in (3, 5, 7, 37))
    roots = []
    for x in range(37):
        z = x
        for m, r, g in W[:-1]:
            z = z*(z+r)*pow(m*g, -1, 37) % 37
        if not z:
            roots.append(x)
    assert tuple(roots) == ROOTS
    assert [x for x in range(9) if x*(x+3) % 9 == 7] == [7, 8]
    for x in (7, 8):
        assert arrow(5, 7, W, 3, (x, 2), (8, 2)) == (53, 4)
    assert arrow(5, 7, W, 7, (2, 1), (2, 1)) == (2, 1)
    for x in good:
        rows, ns, m, b = direct(1, x, 7)
        assert rows == W and m == 1 and b == chart(W, x, Q)
        if x == 142:
            assert ns[:3] == [145, 6865, 28270072] and b.bit_length() == 761
    assert direct(1, 2, 2)[:2] == (((1, 3, 1), (3, 26, 2)), [5, 12])
    rows, ns, m, b = direct(2, 31, 9)
    assert rows == V and m == 1 and ns[:3] == [19, 89, 1545]
    assert b == chart(V, 31, 543632509980) and b.bit_length() == 1152
    print("entry classes mod 11655:", good[:32])
    # Counts of N modulo gQ, only head 7 is possible up through H=10.
    counts = {}
    for g in range(1, 49):
        if g % 7:
            c = sum((n*(7*n-g)-g*Z) % (g*Q) == 0
                    for n in range(5, g*Q, 7))
            if c:
                counts[g] = c
    assert counts == {1: 24, 10: 60, 18: 48, 19: 24, 37: 444, 45: 120, 46: 24}
    print("head 7 one-step pullbacks:", counts)
    for p, x, y in [(2, (3, 2), (1, 2)), (2, (1, 2), (3, 2)),
                    (3, (2, 1), (2, 1)), (5, (4, 1), (7, 2)),
                    (5, (7, 2), (4, 1)), (7, (0, 1), (0, 1))]:
        arrow(1, 6, PAU, p, x, y)
    assert direct(1, 119, 12, 1, 3) == direct(1, 119, 12, 1, 6)
    assert direct(1, 119, 12, 1, 6)[0] == PAU*2
    assert direct(19, 20, 7, 2, 3)[1] == [2, 5, 8, 11, 32, 353, 124256]


def residue(b, history, q):
    """Return reduced denominator mod q from a fresh starting b and (r,mg) rows."""
    if q == 1:
        return 0
    work = q
    ops = []
    for r, D in history:
        x = gcd(D, q)
        if x > 1:
            while (y := gcd(D//x, x)) != 1:
                x *= y
        work *= x
        ops.append((r, x, D//x))
    A, C = b % work, 1
    for r, x, u in ops:
        work //= x
        # x divides this numerator, even on residue representatives.
        A = A*(A+r*C)//x % work
        C = C*C*u % work
    return A*pow(C, -1, q) % q


def classify(m, b):
    last, j = -2, 0
    while b <= max(last, 7)*m:
        # Exact unused-label rule, including the whole initial blocked run.
        t = (b+m-1)//m
        n = max(last+7, t+(5-t) % 7)
        r = m*n-b
        if not r:
            return j+1, None
        h = gcd(b, n)
        g = h*gcd(r//h, h)
        m, b = r//g, b*n//g
        last = n
        j += 1
        assert j < 1000
    hist = []
    while j < 1000:
        if m == 1:
            y = residue(b, hist, Q)
            if entry(y):
                return j, y
        r = (5*m-residue(b, hist, 7*m)) % (7*m)
        if not r:
            assert m == 1
            return j+1, None
        z = residue(b, hist, r)
        g = gcd(r, z*z)
        hist.append((r, m*g))
        m = r//g
        j += 1
    raise AssertionError("unresolved input")


HITS = [
    (2, 31, 9, 9620), (7, 34, 1, 170), (2, 37, 6, 9620),
    (11, 37, 4, 22570), (22, 41, 31, 22570), (9, 67, 7, 15640),
    (2, 73, 9, 9620), (28, 73, 15, 9620), (43, 82, 30, 22570),
    (29, 93, 14, 22570), (5, 96, 6, 20680), (13, 96, 7, 20680),
    (30, 101, 9, 13120), (35, 111, 8, 9620), (49, 116, 22, 9620),
    (7, 118, 22, 9620), (55, 123, 19, 9620), (25, 141, 14, 4300),
    (28, 141, 15, 4300)
]


def check_small():
    hits, ended, units = [], [], []
    for b in range(2, 142):
        if b % 7 == 0:
            continue
        for m in range(1, b):
            if gcd(m, b) != 1:
                continue
            j, y = classify(m, b)
            if y is None:
                ended.append((j, m, b))
                if m == 1:
                    units.append((j, b))
            else:
                hits.append((m, b, j, y))
        if b in (31, 70, 110, 141):
            print("through b =", b, "ended", len(ended), "entries", len(hits), flush=True)
    assert len(ended) == 5292 and max(ended) == (538, 106, 107)
    assert len(units) == 120 and units[0] == (27, 2) and max(units) == (30, 83)
    assert hits == HITS
    print("m, b, first E, residue, first trap:", [(m, b, j, y, j+(0 if y == Z else 7))
                                                   for m, b, j, y in hits])

# k >= v_p(d). No test at omitted places; this is a necessary outer graph.
PLACES = {2: 6, 3: 4, 5: 2, 7: 2, 11: 1, 13: 1, 17: 1}
CASES = [
    (1, 2, 16, 2378, 2635, 299, 112, "odd"),
    (1, 3, 9, 261, 263, 74, 18, "pau"),
    (2, 3, 18, 1894, 1949, 0, 0, ""),
    (1, 4, 17, 5012, 5173, 0, 0, ""),
    (3, 4, 17, 5499, 5743, 0, 0, ""),
    (1, 5, 10, 661, 696, 0, 0, ""),
    (2, 5, 10, 666, 680, 0, 0, ""),
    (3, 5, 10, 412, 415, 0, 0, ""),
    (4, 5, 10, 421, 417, 0, 0, ""),
    (1, 7, 10, 1651, 1773, 0, 0, ""),
    (2, 7, 10, 820, 853, 0, 0, ""),
    (3, 7, 10, 1017, 1066, 0, 0, ""),
    (4, 7, 10, 1058, 1093, 0, 0, ""),
    (5, 7, 10, 1152, 1209, 270, 133, "seven"),
    (6, 7, 10, 779, 806, 0, 0, "")
]


def audit(a, d, H):
    ps = sorted((p for p in PLACES if p <= H or d % p == 0),
                key=lambda p: (d % p != 0, p))
    assert all(PLACES[p] >= vp(d, p) for p in ps)

    @lru_cache(None)
    def image(m, r, g, p, src):
        M = p**PLACES[p]
        P = p**vp(m*g, p)
        V0 = p**vp(m*d, p)
        unit_out = (r//g*d) % p == 0
        c = pow(m*g//P, -1, M)
        out = 0
        for b in range(M*P):
            if not ((src >> (b % M)) & 1):
                continue
            if V0 > 1 and ((b+r-m*a) % V0 or b % p == 0):
                continue
            y = b*(b+r)
            if y % P:
                continue
            z = y//P*c % M
            if unit_out and z % p == 0:
                continue
            out |= 1 << z
        return out

    def allowed(m):
        return (a, d, m) != (2, 3, 1)

    @lru_cache(None)
    def choices(m, j):
        rows = []
        for n in range(1, H+1):
            if not allowed(n) or gcd(n, d) != gcd(j+1, d) or gcd(n, m) != 1:
                continue
            for g in range(1, (d*m-1)//n+1):
                if gcd(g, m*d) != 1:
                    continue
                r = n*g
                if gcd(m*a-r, d) != 1 or (j*(m*a-r)+a*m) % d:
                    continue
                rows.append((n, r, g))
        return rows

    full = tuple((1 << (p**PLACES[p]))-1 for p in ps)
    seen = {(1, m, full) for m in range(1, H+1) if gcd(m, d) == 1 and allowed(m)}
    q = deque(seen)
    pred = defaultdict(list)
    outs = Counter()
    while q:
        old = q.popleft()
        j, m, S = old
        for n, r, g in choices(m, j):
            new = []
            for p, mask in zip(ps, S):
                val = image(m, r, g, p, mask)
                if not val:
                    break
                new.append(val)
            else:
                dest = ((j+1) % d, n, tuple(new))
                if dest not in seen:
                    seen.add(dest)
                    q.append(dest)
                pred[dest].append((old, (m, r, g)))
                outs[old] += 1
    image.cache_clear()
    total, edges = len(seen), sum(outs.values())
    q = deque(s for s in seen if not outs[s])
    while q:
        s = q.popleft()
        seen.remove(s)
        for old, _ in pred[s]:
            outs[old] -= 1
            if not outs[old]:
                q.append(old)
    live = len(seen)
    forward, inn = defaultdict(list), Counter()
    for s in seen:
        for old, w in pred[s]:
            if old in seen:
                inn[s] += 1
                forward[old].append((s, w))
    q = deque(s for s in seen if not inn[s])
    while q:
        s = q.popleft()
        seen.remove(s)
        for dest, _ in forward[s]:
            inn[dest] -= 1
            if not inn[dest]:
                q.append(dest)
    tag = ""
    if seen:
        tag, word = {
            (1, 2): ("odd", tuple((m, ODD[(i+1) % 8], 1) for i, m in enumerate(ODD))),
            (1, 3): ("pau", PAU),
            (5, 7): ("seven", W)
        }[a, d]
        # Every block of length period+1 must be a rotation with its first row repeated.
        paths = {(s, ()) for s in seen}
        L = len(word)
        for _ in range(L+1):
            paths = {(t, block+(w,)) for s, block in paths
                     for t, w in forward[s] if t in seen}
        assert {block for _, block in paths} == {(word*2)[i:i+L+1] for i in range(L)}
    return a, d, H, total, edges, live, len(seen), tag


def odd_filter():
    for i, good in [(0, [4, 11]), (4, [6, 9])]:
        found = []
        for u in range(13):
            b = u
            deriv = 1
            for j in range(i, i+3):
                m, r = ODD[j:j+2]
                deriv *= 2*b+r
                b = b*(b+r)*pow(m, -1, 13) % 13
            r = ODD[(i+4) % 8]
            if not (b+r) % 13:
                found.append(u)
                assert deriv*(2*b+r) % 13
        assert found == good
    # Existence in the compact local product, not an integer witness.
    for i, simple in [(2, [4, 5]), (6, [1, 3, 6, 8])]:
        found = []
        for u in range(11):
            b, deriv = u, 1
            for j in range(i, i+3):
                m, r = ODD[j % 8], ODD[(j+1) % 8]
                deriv *= 2*b+r
                b = b*(b+r)*pow(m, -1, 11) % 11
            r = ODD[(i+4) % 8]
            if not (b+r) % 11 and deriv*(2*b+r) % 11:
                found.append(u)
        assert found == simple
    for i in (1, 3, 5, 7):
        m, r, n = (ODD[j % 8] for j in range(i, i+3))
        assert [u for u in range(1, r, 2) if not (u*(u+r)-m*(r-n)) % (2*r)] == (
            [7, 9] if r == 16 else [1, 7])


if __name__ == "__main__":
    check_positive()
    odd_filter()
    for case in CASES:
        got = audit(*case[:3])
        print("graph:", got, flush=True)
        assert got == case
    check_small()
    print("[EXACT COMPUTATION] PASS")
