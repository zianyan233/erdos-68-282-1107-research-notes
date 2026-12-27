# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""R9-O: local controls, all-bridge transfer, and a finite O replay.
Standard library only. No input files; no period or initial CRT search.
"""
from collections import defaultdict
from itertools import product
from math import gcd


def val(n, p):
    assert n != 0
    e = 0
    while n % p == 0:
        e += 1
        n //= p
    return e


def disk_controls():
    # (p, head, b, gap, input depth, change of center in input radii).
    # Last two rows: derivative tie, including a paid critical shell.
    examples = [(5, 10, 93, 17, 3, 0), (3, 14, 183, 27, 4, 0),
                (5, 8, 37, 3, 3, 0), (3, 8, 39, 1, 3, 0),
                (3, 8, 29, 11, 3, 0), (3, 8, 29, 11, 1, 1),
                (3, 8, 249, 15, 2, 1)]
    cases = set()
    for p, a, b, r, h, shift in examples:
        assert (b+r) % (2*a) == a and b > 3*a and 0 < r < 2*a
        assert gcd(a, b) == 1
        E = val(b, p)
        assert h > E and h >= val(a, p)
        D = a*gcd(r, b*b)
        z, H = b+shift*p**h, h+bool(shift)
        W, N = val(2*z+r, p), val(z+r, p)
        assert H > W and N < h
        out_h = H+W-val(D, p)
        out_E = E+N-val(D, p)
        assert out_h > out_E >= 0
        t = h-E
        if shift:
            assert val(2*b+r, p) >= h and W == h
            assert out_h-out_E == 2*t+1
        if N > E:
            assert out_h-out_E == t-(N-E)
        if W > E:
            assert E == val(r, p) == N and out_h-out_E <= 2*t+1
        cases.add((N > E, W > E, bool(shift)))
        # Normalized secants biject the first two varying digits.
        seen = set()
        for u in range(p*p):
            num = p**H*u*(2*z+r+p**H*u)
            den = D*p**out_h
            f = p**val(den, p)
            assert num % f == 0
            seen.add(num//f*pow(den//f, -1, p*p) % (p*p))
        assert len(seen) == p*p
    assert len(cases) == 4
    print("disk controls:", len(examples), "cases:", len(cases))


def corridor_controls():
    # Four-step p-return with all off-head and fee residues one.
    def image(x, p):
        for _ in range(2):
            x = x*(x+1) % p
        return x*x % p
    assert [x for x in range(29) if image(x, 29) == 28] == [9, 19]
    for root, lift in ((9, 618), (19, 222)):
        assert (image(root+29, 841)-image(root, 841)) % 841
        assert [y for y in range(root, 841, 29) if image(y, 841) == 840] == [lift]
    for p in (5, 17, 29, 53):
        early = image(-pow(2, -1, p), p)
        late = pow(16, -1, p)
        assert (early == p-1) == (p in (5, 53))
        assert (late == p-1) == (p == 17)
    print("four-step corridor: simple roots 9,19 at 29; exceptions 5,17,53")


def pair_controls():
    # Necessary minimum for an odd-to-odd passage in a common mod-8 class.
    for m, n in product(range(1, 8, 2), repeat=2):
        for e in (2, 4, 6, 8):
            k = gcd(8, 2*e)
            for u, v, y in product(range(1, 8, 2), repeat=3):
                if (y+v*n-e) % k:
                    continue
                # y is the even-head denominator, odd label l on previous row.
                for l in range(1, 8, 2):
                    if (u*y-m*l*l+u*e*l) % k == 0:
                        assert (m+u*v*n) % k == 0
                        if m == n and (4 == gcd(4, e) or e % 3 == 0):
                            if e % 3 == 0 and (v % 3 == 0 or u % 3 == 0):
                                continue  # among u,v<8, no such admissible fee
                            assert u*v >= 7
    print("dyadic tolls: OK")


def square(x, mod):
    return any((s*s-x) % mod == 0 for s in range(mod))


def bridges(a, b):
    # a --u--> m --v--> b; all legal odd m and fees bounded by both gaps.
    for m in range(3, 2*a, 2):
        if gcd(m, a*b) != 1:
            continue
        for u in range(1, (2*a-1)//m+1, 2):
            for v in range(1, (2*m-1)//b+1, 2):
                if gcd(a, u) != 1 or gcd(m, v) != 1:
                    continue
                assert u*v < 7
                if gcd(m, u) != 1 or gcd(b, v) != 1:
                    continue  # positive common order would require a square
                if square(-a*b*u*v, m):
                    yield a, (u, m, v), b


def join(x, b, y):
    _, m, v = x
    w, n, _ = y
    assert b % 4 == 2 and gcd(v*w, b) == 1
    return (m+v*w*n) % 4 == 0 and square(-m*n*v*w, b//2)


def choices(edge, p):
    a, (u, m, v), b = edge
    assert u*v % p and m % p
    # Unit denominators are necessary at recurrent fee-free primes.
    # Keep all outputs at a division, even if not simultaneously liftable.
    for z in range(1, p):
        if a % p:
            mid = [z*(z+u*m)*pow(a*u, -1, p) % p]
        elif (z+u*m) % p == 0:
            mid = range(1, p)
        else:
            continue
        for y in mid:
            t = y*(y+v*b)*pow(m*v, -1, p) % p
            if y and t:
                yield z, t, (2*z+u*m)*(2*y+v*b) % p == 0


def trim(graph):
    # Retain the bi-infinite core (including possible connecting paths).
    while True:
        incoming = {j for targets in graph.values() for j in targets}
        live = {i for i in graph if graph[i] and i in incoming}
        if len(live) == len(graph):
            return graph
        graph = {i: graph[i] & live for i in live}


def transfer(heads, primes, forbidden=()):
    edges = [e for a, b in product(heads, repeat=2) if (a, b) not in forbidden
             for e in bridges(a, b)]
    nodes = set()
    for edge in edges:
        for runs in product(*(choices(edge, p) for p in primes)):
            z, t, critical = zip(*runs)
            nodes.add((edge, z, t, critical))
    starts = defaultdict(set)
    for node in nodes:
        starts[node[0][0], node[1]].add(node)
    graph = {}
    for i in nodes:
        (_, x, b), _, t, _ = i
        graph[i] = {j for j in starts[b, t] if join(x, b, j[0][1])}
    core = trim(graph)
    proj = {i[0] for i in core}
    critical = tuple(sum(i[3][k] for i in core) for k in range(len(primes)))
    stats = len(edges), len(nodes), len(core), len(proj), critical
    print("heads", heads, "primes", primes, "stats", stats)
    return stats, proj, core


def switching():
    stats, proj, core = transfer((34, 38), (17, 19), {(34, 34)})
    assert stats == (31, 4076, 258, 16, (31, 0))
    assert any(i[0] == 34 for i in proj)
    assert all(not i[3][1] for i in core)
    for a, p, size in [(14, 7, (3, 9)), (22, 11, (9, 45))]:
        stats, _, _ = transfer((a,), (p,))
        assert stats == (*size, 0, 0, (0,))
    stats, proj, core = transfer((14, 22), (7, 11))
    assert stats == (29, 683, 25, 6, (8, 1))
    expected = {(14, 25, 14), (14, 27, 22), (22, 17, 22),
                (22, 27, 14), (22, 31, 14), (22, 41, 22)}
    assert proj == {(a, (1, m, 1), b) for a, m, b in expected}
    assert not trim({i: {j for j in js if j[0][1][1] != 25}
                     for i, js in core.items() if i[0][1][1] != 25})
    # Mod 3: two fees 1 at 14 -> 25 -> 14 cannot preserve units.
    for z in (1, 2):
        y = z*(z+25)*pow(14, -1, 3) % 3
        assert y == (1, 0)[z-1]
        assert y*(y+14) % 3 == 0
    print("forced 25 and loss of the 3-unit: OK")


O = (8, 11, 16, 13, 16, 11, 8, 13)


def orbit_controls():
    p = 13
    for start, expected in [(0, [4, 11]), (4, [6, 9])]:
        good = []
        for z in range(p):
            y, slope = z, 1
            for j in range(start, start+4):
                a, r = O[j], O[(j+1) % 8]
                slope = slope*(2*y+r) % p
                if a % p:
                    y = y*(y+r)*pow(a, -1, p) % p
                elif (y+r) % p == 0:
                    assert slope != 0
                    good.append(z)
        assert good == expected
    b = b0 = 24292165005  # R7-O verifier, controls()
    for j, a in enumerate(O):
        n = ((b+a-1)//a) | 1
        r = a*n-b
        assert b > 3*a and gcd(a, b) == 1 and r == O[(j+1) % 8]
        assert gcd(r, b*n) == 1
        b *= n
    assert (b-b0) % (b0*b0) == 0 and (b0 % 13, b % 13) == (4, 11)
    assert b.bit_length() == 7984
    print("O branches: OK; one-lap bits", b.bit_length(), "square divisibility: OK")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    disk_controls()
    corridor_controls()
    pair_controls()
    switching()
    orbit_controls()
    print("[EXACT COMPUTATION] PASS")
