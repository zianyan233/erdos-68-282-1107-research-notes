# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""[EXACT COMPUTATION] Finite controls for R10-O, with no workspace inputs."""
from math import gcd, prod

H = (60, 107, 176, 157, 64, 59, 32, 37)
O = (8, 11, 16, 13, 16, 11, 8, 13)
ROOTS = {3: (2,), 5: (1, 3), 11: (4, 5, 6, 7, 8, 9),
         37: (1, 3), 59: (4, 18), 107: (16, 41, 65, 78, 86, 99),
         157: (25, 73)}
HITS = {3: (1, 2, 3, 4, 5, 6), 5: (3, 4, 5)}
DYADIC = {1: (1, 15), 3: (9, 55), 5: (11, 21), 7: (1, 3)}


def say(*args):
    print("[EXACT COMPUTATION]", *args)


def order(x, p):
    assert x > 0
    v = 0
    while x % p == 0:
        v += 1
        x //= p
    return v


def row(a, b):
    assert a > 1 and b > 3*a and b % 2 and gcd(a, b) == 1
    n = (b + a - 1) // a
    n += 1 - n % 2
    r = a*n - b
    assert 0 < r < 2*a
    g = gcd(b*n, r)
    assert g == gcd(b*b, r)
    return r, g, r//g, b*n//g


def odd_block(word, i, size, p, x, depth):
    """[EXACT COMPUTATION] Require units throughout, divide by p only at end."""
    m = p**depth
    deriv = {}
    for k in range(size):
        j = (i+k) % len(word)
        a, r = word[j], word[(j+1) % len(word)]
        if x % p == 0:
            return None
        deriv[j] = (2*x+r) % (p*p)
        if k+1 == size:
            assert order(a, p) == 1
            a //= p
        x = x*(x+r)*pow(a, -1, m) % m
    if x % p:
        return None
    return x//p, tuple(j for j in deriv if deriv[j] % p == 0), tuple(deriv.values())


def odd_tests():
    for a, r in zip(H, H[1:]+H[:1]):
        assert a > 1 and r < 2*a and gcd(a, r) == 1 and (a+r) % 2
    assert prod(H) == 2**17 * prod(ROOTS)
    crt = [(2, 3), (3, 5)]
    for p, roots in ROOTS.items():
        assert all(p % d for d in range(2, p))
        i, = [(j+1) % 8 for j, a in enumerate(H) if a % p == 0]

        def run(x, depth=2):
            return odd_block(H, i, 8, p, x, depth)

        assert tuple(x for x in range(1, p) if run(x)) == roots
        for x in roots:
            assert run(x)[1] == HITS.get(p, ())
            if p in HITS:
                c = {3: 5, 5: 18}[p]
                assert {run(x+p*t, 3)[0] for t in range(p*p)} == {c}
                ds = run(c, 3)[2]
                assert all(ds) and sum(d % p == 0 for d in ds) == len(HITS[p])
                assert ds == {3: (6, 3, 3, 6, 6, 3, 5, 7),
                              5: (12, 19, 20, 20, 5, 19, 13, 13)}[p]
            else:
                assert {run(x+p*t)[0] for t in range(p)} == set(range(p))
        if p not in HITS:
            x, = [roots[0]+p*t for t in range(p)
                  if run(roots[0]+p*t)[0] == roots[0]]
            for k in range((1-i) % 8):
                j = (i+k) % 8
                x = x*(x+H[(j+1) % 8])*pow(H[j], -1, p*p) % (p*p)
            crt.append((x, p*p))
        say("p, cut, roots, hits:", p, i, roots, HITS.get(p, ()))
    return crt


def low_control():
    for i, roots in [(2, (4, 5)), (6, (1, 3, 6, 8, 10))]:
        def run(x):
            return odd_block(O, i, 4, 11, x, 2)
        assert tuple(x for x in range(1, 11) if run(x)) == roots
        assert all(run(x)[1] == ((6,) if x == 10 else ()) for x in roots)
    assert {odd_block(O, 6, 4, 11, 10+11*t, 2)[0] for t in range(11)} == {7}
    say("O at 11: 10 forces 7, excluded at phase 2")


def dyadic():
    # [EXACT COMPUTATION] Lift from the last pair back to the first.
    target, mod = 1, 2
    for i in (7, 5, 3, 1):
        a, r, s = (H+H)[i:i+3]
        d = r & -r
        roots = tuple(x for x in range(1, d, 2)
                      if (x*(x+r)-a*(r-s)) % (2*d) == 0)
        assert roots == DYADIC[i]
        k = mod*d//2

        def pair(x):
            y = x*(x+r)*pow(a, -1, mod*d) % (mod*d)
            assert (y+s) % (2*d) == d
            return y*((y+s)//d)*pow(r//d, -1, mod) % mod

        x, = [x for x in range(roots[0], k, d) if pair(x) == target]
        target, mod = x, k
    assert mod == 2**14
    say("dyadic phase 1 lift:", target, mod)
    return target, mod


def replay(crt):
    x, m = 0, 1
    for y, q in crt:
        x += m*((y-x)*pow(m, -1, q) % q)
        m *= q
    assert (x, m) == (5034950835099344977073, 39991795252372873789440)
    assert x > 3*H[1] and all(x % q == y for y, q in crt)
    b = x
    labels, slopes = [], []
    for i in list(range(1, 8))+[0]:
        r, g, a, c = row(H[i], b)
        labels.append((b+r)//H[i])
        slopes.append(2*b+r)
        assert r == a == H[(i+1) % 8] and g == 1
        assert all(b % p for p in ROOTS)
        for p in ROOTS:
            assert ((2*b+r) % p == 0) == (i in HITS.get(p, ()))
        b = c
    assert b.bit_length() == 16703
    assert (b-x) % (x*x) == 0 and b % 9 == 5 and b % 25 == 18
    say("H seed, modulus, final bits:", x, m, b.bit_length())
    pool = labels+slopes
    total = prod(pool)
    private = [q//gcd(q, total//q) for q in pool]
    assert [q.bit_length() for q in private] == [
        66, 130, 261, 522, 1041, 2088, 4175, 8349,
        71, 137, 264, 522, 1046, 2092, 4180, 8356]
    assert all(gcd(q, t) == 1 for j, q in enumerate(private) for t in private[:j])
    say("disjoint quotients, minimum bits:", len(private), min(q.bit_length() for q in private))
    return x


def charges():
    for a, b, p, expected in [
            (572, 6310610131, 15, (1033, 2048, 3375, 225)),
            (26, 3677, 15, (41, 14, 15, 15))]:
        r, g, u, y = row(a, b)
        s, h, v, z = row(u, y)
        t, f, w, end = row(v, z)
        d, k = 2*b+r, 4*a*g*s-r*r
        assert g == h == 1 and (r, s, t, f) == expected
        assert d % p == k % p == 0 and gcd(p, b*a*r*y*s) == 1
        assert d*d+k == 4*a*g*(y+s)
        if w == p:
            assert gcd(k, p*p) == gcd(z, p*p) == gcd(2*z+t, p*p) == p
            assert gcd(end, p) == 1 and k == 3618735
        else:
            assert w == 1 and k == -225 and z % (p*p) == 0
        say("joint hit: a, b, K, b2, fee, next head:", a, b, k, z, f, w)


def audit(a, b, length):
    rows = []
    for _ in range(length):
        if a == 1:
            break
        r, g, c, y = row(a, b)
        rows.append((a, b, r, g, 2*b+r))
        a, b = c, y
    a_end, y_end = a, b
    for i, (a, b, r, g, d) in enumerate(rows):
        u, v = -r*r, 4*a*g
        for h, y, s, f, e in rows[i+1:]:
            assert u and 2*u+s*v
            assert (v*y-u) % (d*d) == 0
            assert (2*u+s*v) % gcd(d*d, e) == 0
            assert u % gcd(d*d, y) == 0
            u, v = u*(u+s*v), h*f*v*v
    for p in (3, 5, 7, 11, 13, 17, 19):
        cuts = [order(b, p) for _, b, *_ in rows] + [order(y_end, p)]
        rises, drops, taxes, fees, triggers = [], [], [], [], []
        for i, (a, b, r, g, d) in enumerate(rows):
            e, t = cuts[i:i+2]
            w, fee = order(d, p), order(g, p)
            drop = max(e-t, 0)
            tax = e if w > e > 0 else 0
            assert not (drop and tax)
            assert fee >= 2*drop + tax
            if drop:
                assert order((b+r)//a, p) == e and fee == 2*e-t
            if tax:
                assert t == e == fee == order(r, p) == order(b+r, p)
            h = 0
            if i+1 < len(rows) and e == 0 and w > 0:
                s = rows[i+1][2]
                if s % p:
                    k = order(abs(4*a*g*s-r*r), p)
                    h = min(2*w, k)
                    assert t == 0 and cuts[i+2] >= h
                    if 2*w != k:
                        assert cuts[i+2] == h
            rises.append(max(t-e, 0))
            drops.append(drop)
            taxes.append(tax)
            fees.append(fee)
            triggers.append(h)
            assert 2*sum(drops)+sum(taxes) <= sum(fees)
        assert sum(triggers) <= sum(rises)
        heads = [i for i, a in enumerate([row[0] for row in rows]+[a_end]) if a % p == 0]
        for left, right in zip(heads, heads[1:]):
            assert cuts[left] == cuts[right] == 0
            span = slice(left, right)
            # Only triggers whose second step lands inside the corridor.
            charge = sum(triggers[left:right-1])
            tax = sum(taxes[span])
            bound = max(charge, int(tax > 0))
            assert sum(rises[span]) == sum(drops[span]) >= bound
            assert sum(fees[span]) >= tax + 2*bound
    return len(rows)


def content():
    # Theorem D: one phase-1 lap, using only the active factors at 3 and 5.
    active = 2*prod(ROOTS)
    v = 2*active
    u = 1000*v+1
    hits = {p: odd_block(H, 1, 8, p, c, 3)[1] for p, c in ((3, 5), (5, 18))}
    for i in range(1, 9):
        a, r = H[i % 8], H[(i+1) % 8]
        assert gcd(u, v) == gcd(u*(u+r*v), active) == 1
        num = 2*u+r*v
        assert gcd(num, active) == 2 and num % 4 == 2
        if i in (3, 4, 5):
            factor = prod(p for p in hits if i in hits[p])
            assert factor == 15
            assert factor*(num//2) > 15*u  # lower bound for C(D_i) vs 15 C(b_i)
        u, v = u*(u+r*v), a*v*v
    say("Theorem D: content ratio > 15 at phases 3, 4, 5")


def main():
    if not __debug__:
        raise SystemExit("run without -O")
    content()
    low_control()
    seed = replay(odd_tests()+[dyadic()])
    charges()
    tests = [(107, seed, 8), (572, 6310610131, 5), (26, 3677, 3),
             (8, 24292165005, 8), (8, 1531, 5), (34, 15343, 5)]
    tests += [(a, b, 6) for a in range(2, 45)
              for b in range(3*a+1, 3*a+60) if b % 2 and gcd(a, b) == 1]
    # Settled 3-head corridors with a nonunit hit and a unit trigger, respectively.
    audit(40, 229, 4)
    audit(25, 163, 5)
    count = sum(audit(*case) for case in tests)
    say("defect and fee controls: starts, rows:", len(tests), count)
    assert (len(tests), count) == (1055, 3842)
    say("PASS")


if __name__ == "__main__":
    main()
