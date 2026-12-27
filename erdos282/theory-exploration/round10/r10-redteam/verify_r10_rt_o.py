# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent finite checks for R10-RT-O. No files, imports from the lab or floats."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, prod
from operator import ne
from typing import NamedTuple


H = (60, 107, 176, 157, 64, 59, 32, 37)
O = (8, 11, 16, 13, 16, 11, 8, 13)
SEED = 5034950835099344977073
S = (2, 3, 5, 11, 37, 59, 107, 157)
PHASES = (1, 2, 3, 4, 5, 6, 7, 0)
MARKED = {3: PHASES[:6], 5: PHASES[2:5]}
stats = Counter()


def val(n, p):
    assert n and p > 1
    n = abs(n)
    k = 0
    while not n % p:
        k += 1
        n //= p
    return k


def factors(n):
    d = 2
    while d*d <= n:
        if n % d == 0:
            yield d
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        yield n


def edges(word, start, length):
    return [(j % 8, word[j % 8], word[(j+1) % 8])
            for j in range(start, start+length)]


def backwards(path, p):
    """Pull back the final linear constraint; never divide on a singular row."""
    _, a, r = path[-1]
    assert val(a, p) == 1
    states = {(-r) % p: ()}
    for j, a, r in reversed(path[:-1]):
        assert a % p
        new = {}
        for x in range(1, p):
            y = x*(x+r)*pow(a, -1, p) % p
            if y in states:
                new[x] = ((j,) if (2*x+r) % p == 0 else ()) + states[y]
        states = new
    return states


def image(path, x, modulus):
    """Homogeneous numerator/denominator; cancel the whole block cost only once."""
    u, v, cost = x, 1, 1
    derivatives = []
    for _, a, r in path:
        derivatives.append((2*u+r*v)*pow(v, -1, modulus) % modulus)
        u, v = u*(u+r*v) % modulus, a*v*v % modulus
        cost *= gcd(a, modulus)
    assert gcd(v, modulus) == cost and u % cost == 0
    m = modulus // cost
    return u//cost * pow(v//cost, -1, m) % m, tuple(derivatives)


def simple(path, p, roots):
    """All outputs at precision two and a short, nonconstant address."""
    for x in roots:
        outputs = {image(path, y, p**3)[0] for y in range(x, p**3, p)}
        assert len(outputs) == p*p
    symbols = (roots[0], roots[0], roots[-1], roots[0], roots[0], roots[0])
    x, m = symbols[-1], p
    for symbol in reversed(symbols[:-1]):
        # Lift one input digit at a time to invert this branch.
        y, q = symbol, p
        while q <= m:
            y, = (z for z in range(y, q*p, q)
                  if image(path, z, q*p)[0] == x % q)
            q *= p
        x, m = y, q
    prefix = path[:(1-path[0][0]) % 8]
    cuts, transported = [], []
    for s in symbols:
        assert x % p == s
        cuts.append(x)
        transported.append(image(prefix, x, m)[0])
        if m > p:
            x = image(path, x, m)[0]
            m //= p
    for i, j in combinations(range(len(symbols)), 2):
        match = next((k for k in range(len(symbols)-j)
                      if ne(symbols[i+k], symbols[j+k])), None)
        if match is not None:
            assert val(cuts[j]-cuts[i], p) == match
            assert (transported[j]-transported[i]) % (p**match) == 0
    fixed, = (z for z in range(roots[0], p*p, p)
              if image(path, z, p*p)[0] == roots[0])
    return image(prefix, fixed, p*p)[0]


def critical(path, p, roots):
    c, gain, ds = {
        3: (5, 5, (6, 3, 3, 6, 6, 3, 5, 7)),
        5: (18, 2, (12, 19, 20, 20, 5, 19, 13, 13))
    }[p]
    assert c % p in roots
    for x in roots:
        assert {image(path, y, p**3)[0] for y in range(x, p**3, p)} == {c}
    actual = tuple(d % (p*p) for d in image(path, c, p**3)[1])
    assert actual == ds and sum(val(d, p) for d in ds)-1 == gain
    for h in range(2, 9):
        mod = p**(h+gain+2)
        for digit in range(1, p):
            diff = image(path, c+digit*p**h, mod)[0] - image(path, c, mod)[0]
            assert val(diff, p) == h+gain
    # Several cuts, keeping enough precision even after the singular divisions.
    m = p**45
    B = [SEED % m]
    for _ in range(6):
        B.append(image(path, B[-1], m)[0])
        m //= p
        assert B[-1] % (p*p) == c
    for i, j in combinations(range(1, len(B)), 2):
        base = val(B[j-i+1]-B[1], p)
        exponent = base+(i-1)*gain
        assert base >= 2 and p**exponent < m
        assert val(B[j]-B[i], p) == exponent
    print("  c, D, gain, v(B2-B1):", c, ds, gain, val(B[2]-B[1], p))


def dyadic():
    # Forward tests on odd labels, not a backward CRT lift.
    expected = {1: (16, [1, 15]), 3: (64, [9, 55]),
                5: (32, [11, 21]), 7: (4, [1, 3])}

    def pair(j, x, m):
        a, r, t = (H[k % 8] for k in range(j, j+3))
        d = 1 << val(r, 2)
        # The first numerator gains one bit before dividing by d.
        y = x*(x+r)*pow(a, -1, 2*m) % (2*m)
        if ne((y+t) % (2*d), d):
            return None
        q = m*2//d
        n = ((y+t)//d)*pow(r//d, -1, q) % q
        assert n % 2 == y % 2 == 1
        return y*n % q, q

    for j, (d, roots) in expected.items():
        assert 1 << val(H[(j+1) % 8], 2) == d
        assert [x for x in range(1, d, 2) if pair(j, x, 2*d)] == roots
        for x in roots:
            assert {pair(j, y, d*16)[0] for y in range(x, d*16, d)} == set(range(1, 32, 2))
        print("2 phase, d, disks:", j, d, roots)
    codes = {}
    for seed in range(1, 1 << 14, 2):
        x, m, code = seed, 1 << 14, []
        for j, (d, roots) in expected.items():
            if x % d not in roots:
                break
            code.append(x % d)
            x, m = pair(j, x, m)
        else:
            assert (x, m) == (1, 2) and tuple(code) not in codes
            codes[tuple(code)] = seed
    assert len(codes) == 16
    seed = codes[min(codes)]
    # Return into the initial branch, with four bits of output precision.
    candidates = []
    for z in range(seed, 1 << 17, 1 << 14):
        x, m = z, 1 << 17
        for j in expected:
            assert val(2*x+H[(j+1) % 8], 2) == 1
            x, m = pair(j, x, m)
        if x == z % 16:
            candidates.append(z)
    assert len(candidates) == 1
    return seed


def local():
    specs = {3: (1, [2]), 5: (1, [1, 3]), 11: (3, list(range(4, 10))),
             37: (0, [1, 3]), 59: (6, [4, 18]),
             107: (2, [16, 41, 65, 78, 86, 99]), 157: (4, [25, 73])}
    assert sorted(set(factors(prod(H)))) == list(S)
    for word in H, O:
        for _, a, r in edges(word, 0, 8):
            assert 0 < r < 2*a and gcd(a, r) == 1 and (a-r) % 2
    congruences = {2**14: dyadic()}
    for p, (cut, roots) in specs.items():
        assert [(j+1) % 8 for j, a in enumerate(H) if not a % p] == [cut]
        path = edges(H, cut, 8)
        table = backwards(path, p)
        assert sorted(table) == roots and set(table.values()) == {MARKED.get(p, ())}
        print("odd p, cut, roots, hits:", p, cut, roots, table[roots[0]])
        if p in MARKED:
            critical(path, p, roots)
            congruences[p] = roots[-1]  # reductions of the two return constants
        else:
            congruences[p*p] = simple(path, p, roots)
            for start in range(8):
                prefix = edges(H, start, (cut-start) % 8)
                # Rational test at a positive point, including the empty map.
                x, slope = Fraction(1), Fraction(1)
                for _, a, r in prefix:
                    slope *= (2*x+r)/a
                    x = x*(x+r)/a
                assert slope > 0
    # Truncated initial phase 5 is not a complete phase-1 lap.
    suffix = edges(H, 5, 4)
    assert backwards(suffix, 5) == {1: (), 2: (), 4: (5,)}
    assert len({image(suffix, x, 125)[0] for x in range(1, 125, 5)}) == 25
    for j, roots in [(2, [4, 5]), (6, [1, 3, 6, 8, 10])]:
        path = edges(O, j, 4)
        assert backwards(path, 11) == {x: ((6,) if x == 10 else ()) for x in roots}
        for x in roots:
            out = {image(path, z, 121)[0] for z in range(x, 121, 11)}
            assert out == ({7} if x == 10 else set(range(11)))
    print("O: phase 6, 10 -> 7; phase 2 rejects 7")
    t = 2
    i, j = t+1, t+2
    next_t = t+3+256**j
    length = next_t-j
    assert length == 4294967297 and t < i < j and i+length == next_t-1
    assert length > 256**j and j+length == next_t
    print("157: first marker gap and common length:", next_t-t, length)
    M = prod(congruences)
    seed = sum(x*(M//q)*pow(M//q, -1, q) for q, x in congruences.items()) % M
    assert M == 39991795252372873789440 and seed == SEED
    print("CRT residues by modulus:", congruences)
    print("CRT seed and modulus:", seed, M)
    return seed


class Row(NamedTuple):
    a: int
    b: int
    n: int
    r: int
    g: int
    D: int
    next_a: int
    next_b: int


def run(a, b, limit):
    # Let Fraction perform reduction. Recover fees from the lost denominator.
    f = Fraction(a, b)
    assert (f.numerator, f.denominator) == (a, b) and 3*a < b and b % 2
    lower, rows = Fraction(b, 2*a), []
    for _ in range(limit):
        A, B = f.numerator, f.denominator
        if A == 1:
            break
        assert B*lower.denominator >= 2*A*lower.numerator
        n = 2*((B+A-1)//(2*A))+1
        assert (n-2)*A < B < n*A and n % 2
        r = n*A-B
        f -= Fraction(1, n)
        c, y = f.numerator, f.denominator
        fee, rem = divmod(B*n, y)
        assert rem == 0 and c*fee == r and gcd(r, B*B) == fee
        assert y > n*c and fee % 2 and gcd(A, c) == 1 and (A+c) % 2
        D = B+A*n
        assert 6*B < 3*D < 8*B
        rows.append(Row(A, B, n, r, fee, D, c, y))
        lower *= lower
    return rows


def defect(row, next_gap):
    k = 4*row.a*row.g*next_gap-row.r**2
    assert k and row.D**2+k == 4*row.a*row.g*(row.next_b+next_gap)
    return k


def charges(rows):
    N = len(rows)
    heads = [r.a for r in rows]+[rows[-1].next_a]
    den = [r.b for r in rows]+[rows[-1].next_b]
    G = prod(r.g for r in rows)
    assert G*heads[-1] < (1 << N)*heads[0]
    K = [defect(x, y.r) for x, y in zip(rows, rows[1:])]
    support = {3, 5, 7, 11, 13, 17, 19}
    for a in heads+[r.g for r in rows]:
        support.update(factors(a))
    support.discard(2)
    total_settled = total_events = 1
    events = {}
    for p in sorted(support):
        E = [val(b, p) for b in den]
        costs, weights, rises = [], [], []
        triggers = []
        for i, row in enumerate(rows):
            e, t = E[i:i+2]
            w, f, u = val(row.D, p), val(row.g, p), val(row.n, p)
            assert t == e+u-f and f == min(val(row.r, p), 2*e)
            if ne(e, u):
                assert t == max(e, u)
            drop, hit = t < e, w > e > 0
            assert not (drop and hit)
            if drop:
                stats['drops'] += 1
                stats['partial drops'] += int(t > 0)
                assert w == e == u and f == 2*e-t
            if hit:
                stats['nonunit'] += 1
                stats['heavy'] += int(e > 1)
                assert e == t == f == u == val(row.r, p) == val(row.b+row.r, p)
            costs.append(max(0, e-t))
            weights.append(e if hit else 0)
            assert f >= 2*costs[-1]+weights[-1]
            h = 0
            if w and e == 0:
                assert row.a*row.r*row.g*row.next_a % p and t == 0
                stats['unit with other fee'] += int(row.g > 1)
                if i+1 < N:
                    nxt = rows[i+1]
                    assert nxt.a*nxt.g % p
                    if nxt.r % p:
                        order = val(K[i], p)
                        h = min(2*w, order)
                        assert E[i+2] >= h
                        if ne(2*w, order):
                            assert E[i+2] == h
                        elif E[i+2] > h:
                            stats['cancellation'] += 1
                    else:
                        assert K[i] % p and E[i+2] == 0
                        stats['excluded gap'] += 1
            if h:
                triggers.append(i)
            rises.append(h)
        events[p] = triggers
        P, T = sum(costs), sum(weights)
        A = sum(max(0, y-x) for x, y in zip(E, E[1:]))
        assert P == A+E[0]-E[N] and A >= sum(rises) and val(G, p) >= 2*P+T
        for i, j in zip(triggers, triggers[1:]):
            assert j >= i+3 and E[j] == 0
            assert sum(costs[i+2:j]) >= rises[i]
        total_events *= p**(2*max(0, len(triggers)-1))
        visits = [i for i, a in enumerate(heads) if not a % p]
        for l, u in combinations(visits, 2):
            assert E[l] == E[u] == 0
            cuts = [j for j in visits if l <= j <= u]
            B = stronger = 0
            for x, y in zip(cuts, cuts[1:]):
                hit = int(any(weights[x:y]))
                B += hit
                stronger += 2*max(hit, sum(rises[x:y-1]))
            Hsum, tax = sum(rises[l:u-1]), sum(weights[l:u])
            exp = tax+2*max(Hsum, B)
            assert exp >= 3*B and tax+stronger >= exp
            assert val(prod(row.g for row in rows[l:u]), p) >= tax+stronger
            stats['settled T'] += int(tax > 0)
            stats['settled H'] += int(Hsum > 0)
            if l == visits[0] and u == visits[-1]:
                total_settled *= p**exp
    assert G % total_events == G % total_settled == 0
    return events


def examples():
    assert 225 > 2**7
    for a, b, gaps, fee, last, K, orders in (
            (572, 6310610131, [1033, 2048, 3375], 225, 15, 3618735, (1, 1)),
            (26, 3677, [41, 14, 15], 15, 1, -225, (3, 2))):
        rows = run(a, b, 3)
        x, y, z = rows
        assert [row.r for row in rows] == gaps and [row.g for row in rows] == [1, 1, fee]
        assert z.next_a == last and defect(x, y.r) == K
        assert x.D == (12621221295 if last == 15 else 7395)
        for p, power in zip((3, 5), orders):
            es = [val(r.b, p) for r in rows]+[val(z.next_b, p)]
            ws = [val(r.D, p) for r in rows]
            assert es == [0, 0, power, 0 if last == 15 else power]
            assert ws == [1, 0, 1] and val(K, p) == (1 if last == 15 else 2)
            print("example a, p, E, W, h, fee:", a, p, es, ws, min(2*ws[0], val(K, p)), fee)
        event = charges(rows)
        assert event[3] == event[5] == [0]
    events = charges(run(99, 967, 8))
    assert events[3] == [2, 6] and events[5] == [1]
    print("99/967 interleaving: 5 at 1; 3 at 2,6")
    for a, b, i, expected in ((40, 229, 2, (1, 2, 1, 1, 1)),
                              (40, 229, 3, (1, 1, 1, 2, 0)),
                              (9, 67, 1, (2, 2, 2, 3, 1)),
                              (5, 79, 3, (2, 3, 2, 2, 2))):
        row = run(a, b, i+1)[i]
        observed = tuple(val(q, 3) for q in (row.b, row.D, row.n, row.g, row.next_b))
        assert observed == expected
        print("a, b, i, (E,W,v3(n),v3(g),E'):", a, b, i, observed)
    corridor = run(25, 163, 5)
    assert corridor[1].a == 12 and corridor[4].next_a == 6
    assert defect(corridor[2], corridor[3].r) == 3288
    assert prod(x.g for x in corridor[1:]) == 9


def private(pool):
    # Strip one other slot at a time, preserving multiplicity.
    result = []
    for i, q in enumerate(pool):
        for j, other in enumerate(pool):
            if ne(i, j):
                q //= gcd(q, other)
        result.append(q)
    assert all(gcd(x, y) == 1 for x, y in combinations(result, 2))
    return result


def separation(rows):
    N = len(rows)
    choices = [r.n for r in rows]
    den = [r.b for r in rows]+[rows[-1].next_b]
    heads = [r.a for r in rows]+[rows[-1].next_a]
    G = prod(r.g for r in rows)
    all_n = prod(choices)
    all_D = prod(r.D for r in rows)
    assert den[0]*all_n == G*den[-1]
    for i, row in enumerate(rows):
        d = row.D
        U, V = -row.r**2, 4*row.a*row.g
        p = next(factors(row.a))
        order = val(U, p)-val(V, p)
        if p == 2:
            assert order == -2-val(row.a, 2) <= -3
            stats['even'] += 1
            stats['pure two'] += int(row.a & (row.a-1) == 0)
        else:
            assert order == -val(row.a, p)
        for t in range(i+1, N+1):
            assert U and (V*den[t]-U) % (d*d) == 0
            assert U % gcd(d*d, den[t]) == 0 and val(U, p)-val(V, p) == order
            if t == N:
                break
            future = rows[t]
            clash = 2*U+future.r*V
            assert clash and clash % gcd(d*d, future.D) == 0
            old = (V*den[t]-U)*(V*den[t]+U+future.r*V)
            U, V = U*(U+future.r*V), future.a*future.g*V**2
            order = 2*order-val(future.a*future.g, p)
            assert V*den[t+1]-U == old
        before = prod(r.g for r in rows[:i])
        assert all((before*row.b) % b == 0 for b in den[:i+1])
        assert row.r % gcd(d, row.b) == 0
        pieces = den + heads + choices + [r.g for r in rows] + [r.D for r in rows if r is not row]
        M = all_D//d * prod(den)*prod(heads)*all_n*G
        assert M == prod(pieces) and prod(gcd(d, q) for q in pieces) % gcd(d, M) == 0
        assert G % gcd(row.n, den[0]*(all_n//row.n)) == 0
        for j, other in enumerate(rows):
            if j > i:
                bound = prod(r.g for r in rows[:j])*other.r
            else:
                bound = row.g*gcd(den[i+1], other.D**2)
            assert bound % gcd(row.n, other.D) == 0
    private(choices + [r.D for r in rows[N//2:]])


def ordinary(seed):
    rows = run(107, seed, 8)
    for row, (j, a, r) in zip(rows, edges(H, 1, 8)):
        assert (row.a, row.r, row.g) == (a, r, 1) and row.n < row.b
        assert gcd(row.b*row.n, prod(S)) == 1
        assert [p for p in S[1:] if row.D % p == 0] == [p for p in MARKED if j in MARKED[p]]
    end = rows[-1].next_b
    assert len(rows) == 8 and rows[-1].next_a == 107 and end.bit_length() == 16703
    assert seed < end < seed**256 and (end-seed) % seed**2 == 0
    assert (end % 9, end % 25) == (5, 18)
    pool = [r.n for r in rows]+[r.D for r in rows]
    bits = [x.bit_length() for x in private(pool)]
    assert bits == [66, 130, 261, 522, 1041, 2088, 4175, 8349,
                    71, 137, 264, 522, 1046, 2092, 4180, 8356]
    print("lap end bits, private bits:", end.bit_length(), bits)
    separation(rows)
    e = charges(rows)
    assert not e[3] and not e[5]


def content():
    radical = prod(S)
    v = 2*radical
    u = 1000*v+1
    labels = 1
    for j, a, r in edges(H, 1, 12):
        n, d = u+r*v, 2*u+r*v
        assert gcd(u*n, radical) == 1 and v % (2*radical) == 0
        assert gcd(n, labels) == gcd(u, v) == 1
        assert gcd(d, radical**2) == 2 and gcd(n, a*v) == 1
        assert 3*a*v < u < n < u+2*a*v and ne(a*n, u+r)
        # At S, v2(D)=1 on odd heads, 0 otherwise. Odd support
        # orders are exactly those computed on the periodic branch disks.
        active = (1+a % 2)*prod(p for p in MARKED if j in MARKED[p])
        if j in MARKED[5]:
            assert active in (15, 30) and active*(d//2) > 15*u
        labels *= n
        u, v = u*n, a*v*v
        assert u == (2000*radical+1)*labels and gcd(u, v) == 1
    print("content: 12 rational rows, synchronized outside factors > U")


def main():
    if not __debug__:
        raise SystemExit("Run without optimization.")
    ordinary(local())
    examples()
    content()
    starts = steps = 0
    for a in range(2, 56):
        for delta in range(1, 121):
            b = 3*a+delta
            if b % 2 and gcd(a, b) == 1:
                rows = run(a, b, 7)
                charges(rows)
                separation(rows)
                starts += 1
                steps += len(rows)
    assert all(stats[key] for key in ('drops', 'partial drops', 'nonunit', 'heavy',
               'unit with other fee', 'excluded gap', 'cancellation', 'settled T',
               'settled H', 'pure two'))
    print("additional grid starts, rows:", starts, steps)
    print("all controls including examples:", dict(stats))
    print("R10-RT-O: PASS (finite checks only)")


if __name__ == '__main__':
    main()
