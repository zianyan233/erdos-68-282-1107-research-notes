# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Independent finite tests for R13-RT-O. No imports from the project or disk I/O."""
from bisect import bisect_right
from fractions import Fraction
from itertools import combinations, product
from math import gcd, prod

if not __debug__:
    raise RuntimeError("enable assertions")

H = [8, 11, 16, 13, 16, 11, 8, 13]
WITNESS = 24292165005


def order(x, p):
    assert x
    k = 0
    while not x % p:
        k += 1
        x //= p
    return k


def edges(heads):
    return list(zip(heads, heads[1:]))


def branches(p, chain):
    """Enumerate *internal* residue paths ending just before a p-division."""
    assert chain[-2] % p == 0
    if p == 2:
        return [tuple([1]*len(chain[:-1]))], []
    good, bad = [], []
    for x in range(1, p):
        path = [x]
        for a, r in edges(chain)[:-1]:
            path.append(path[-1]*(path[-1]+r)*pow(a, -1, p) % p)
        if 0 in path or (path[-1]+chain[-1]) % p:
            continue
        critical = any((2*b+r) % p == 0 for b, r in zip(path, chain[1:]))
        (bad if critical else good).append(tuple(path))
    return good, bad


def root(p, power, b, c, x):
    """Newton solve x^2+b*x+c = 0 on a simple disk to modulus power."""
    assert (x*(x+b)+c) % p == 0 and (2*x+b) % p
    m = p
    while m < power:
        m = min(m*m, power)
        x = (x-(x*(x+b)+c)*pow(2*x+b, -1, m)) % m
    assert (x*(x+b)+c) % power == 0
    return x


def pull(p, chain, outputs, all_paths=True):
    # An output is (set of representatives, precision modulus). Invert
    # row by row; at 2 solve for (x-1)/2 after removing content 4.
    paths, _ = branches(p, chain)
    assert paths
    vals, mod = outputs
    if not all_paths:
        paths = paths[:1]
    result = set()
    for path in paths:
        ys, m = vals, mod
        for (a, r), start in reversed(list(zip(edges(chain), path))):
            m *= p**order(a, p)
            if p == 2 and a % 2:
                assert m >= 16 and r % 8 == 0
                assert all((1+r-a*y) % 8 == 0 for y in ys)
                us = (0, 1) if all_paths else (0,)
                ys = [1+2*root(2, m//4, 1+r//2, (1+r-a*y)//4, u)
                      for y in ys for u in us]
                m //= 2
            else:
                ys = [root(p, m, r, -a*y, start) for y in ys]
        assert result.isdisjoint(ys) and len(set(ys)) == len(ys)
        result.update(ys)
    return result, m


def backward(p, chains, all_paths=True):
    data = ({1}, 2) if p == 2 else ({0}, 1)
    for chain in reversed(chains):
        # To test only divisibility at the final odd head, output mod 1.
        data = pull(p, chain, data, all_paths)
    return data


def segments(p, h, rows):
    pos = 0
    blocks = []
    for i, a in enumerate(h[:-1]):
        if a % p == 0:
            blocks.append(h[pos:i+2])
            pos = i+1
            if pos >= rows:
                return blocks
    raise ValueError("incomplete terminal guard")


def classes(p, laps):
    return backward(p, segments(p, H*(laps+2), 8*laps))


def charts():
    for p, j, length, allowed in [
        (11, 0, 2, [2, 9]), (11, 2, 4, [4, 5]), (11, 6, 4, [1, 3, 6, 8]),
        (13, 0, 4, [4, 11]), (13, 4, 4, [6, 9])]:
        h = (H*2)[j:j+length+1]
        ok, bad = branches(p, h)
        assert [x[0] for x in ok] == allowed
        assert [x[0] for x in bad] == ([10] if j == 6 else [])
        if j == 0 and p == 11:
            assert {x[1] for x in ok} == {6}
        if p == 13:
            slopes = []
            for path in ok:
                num = prod(2*b+r for b, r in zip(path, h[1:]))
                slopes.append(num*pow(prod(h[:-2]), -1, p) % p)
            assert slopes == {0: [12, 1], 4: [2, 11]}[j]
        for path in bad:
            for x in range(path[0], p*p, p):
                for a, r in edges(h)[:-1]:
                    x = x*(x+r)*pow(a, -1, p*p) % (p*p)
                assert x*(x+h[-1]) % (p*p) == 7*p
    assert backward(2, [H[:2]]) == ({13}, 16)
    for i in range(1, 8, 2):
        disk, m = backward(2, [(H*2)[i:i+3]])
        assert disk == {8: {1, 7}, 16: {7, 9}}[m]


def merge(x, m, y, n):
    return x + m*((y-x)*pow(m, -1, n) % n)


def wrapped(two, eleven, thirteen, floor=25):
    # First combine only the odd moduli. Changing an odd representative
    # by k*odd advances by k in the scaled dyadic circle.
    a, m = two
    b, n = eleven
    c, t = thirteen
    odd = n*t
    inv = pow(odd, -1, m)
    circle = sorted(x*inv % m for x in a)
    step = pow(n, -1, t)
    best = {2: floor+m*odd, 9: floor+m*odd}
    for y in b:
        guard = y % 11
        for z in c:
            v = y+n*((z-y)*step % t)
            v = floor+(v-floor) % odd
            key = v*inv % m
            index = bisect_right(circle, key-1)
            k = (circle[index % len(circle)]-key) % m
            if v+k*odd < best[guard]:
                best[guard] = v+k*odd
    for g, x in best.items():
        assert x % 11 == g and x % m in a and x % n in b and x % t in c
    return best


def replay(x, h, rows, active, check197=False):
    # Enough precision to certify even the last label. No modular division.
    assert x > 3*h[0]
    m = active*prod(h[:rows])
    hit, state = [], []
    for j, (a, r) in enumerate(edges(h)[:rows]):
        x %= m
        assert 0 < r < 2*a and gcd(a, r) == gcd(x, active) == 1
        assert gcd(a, x) == 1
        n, rem = divmod(x+r, a)
        assert not rem and gcd(n, active) == 1 and gcd(x*n, r) == 1
        if check197:
            if j % 8 == 0:
                state.append(x % 197)
            if (2*x+r) % 197 == 0:
                hit.append(j)
                assert (2*x+r) % 197**2 == 197
        x *= n
        m //= a
    return hit, state+[x % 197]


def minimum_checks():
    answers = []
    for n in range(1, 5):
        lists = [classes(p, n) for p in (2, 11, 13)]
        counts = [len(s) for s, m in lists]
        assert counts == [16**n, 2*8**n, 4**n]
        assert [m for _, m in lists] == [16*1024**n, 11*121**n, 169**n]
        assert all(sum(x % 11 == g for x in lists[1][0]) == 8**n for g in (2, 9))
        results = wrapped(*lists)
        if n == 1:
            all_x = [merge(merge(x, 16384, y, 1331), 16384*1331, z, 169)
                     for x, y, z in product(*(s for s, m in lists))]
            for f in (25, min(all_x), max(all_x)+1):
                test = wrapped(*lists, floor=f)
                assert all(test[g] == min(f+(x-f) % (16384*1331*169)
                                          for x in all_x if x % 11 == g) for g in test)
            assert all(WITNESS % m in s for s, m in lists)
        winner = min(results.values())
        replay(winner, H*(n+1), 8*n, 286)
        if n == 2:
            for s, m in lists[:2]:
                assert winner % m == 362129395029389 % m
        print("laps", n, "counts", counts, "minimum by guard", results)
        answers.append(winner)
    assert answers == [5767181, 63081551245, 2237777364276621, 27241900084549248349]
    assert answers[-1] > 1 << 64
    return answers


def forks():
    assert (123904 % 13, 176 % 13, pow(11, 6, 13)) == (1, 7, 12)
    rows = [[], [], [], []]
    total = 0
    # Invert the final two choices separately, regroup by projection.
    for j in range(12):
        chains = segments(13, H*7, 4*(j+1))
        kids, m = backward(13, chains)
        parents = {}
        for x in kids:
            q, r = divmod(x, m//13)
            parents.setdefault(r, []).append(q)
        assert len(parents) == 2**j and all(len(d) == 2 for d in parents.values())
        total += len(parents)
        for offset, unit in ((0, 1), (2, 7)):
            deltas = {(a-b)*pow(unit, -1, 13) % 13 for a, b in parents.values()}
            sigma, = {min(t, 13-t) for t in deltas}
            rows[offset+j%2].append(sigma)
        if j == 3:
            step = 47910207488
            assert step == 176*123904*13**3 and WITNESS < step < 2*WITNESS
            ts = [t for t in range(13) if (WITNESS+t*step) % m in kids]
            assert ts == [0, 10]
            for t, want in zip(ts, (6, 9)):
                x, mod = (WITNESS+t*step) % m, m
                for a, r in edges(H*2)[:12]:
                    if a == 13:
                        assert (x+r) % 13 == 0
                        mod //= 13
                        x = x*((x+r)//13) % mod
                    else:
                        x = x*(x+r)*pow(a, -1, mod) % mod
                assert x == want
    assert rows == [[6,3,5,4,2,1], [3,5,4,2,1,6], [1,6,3,5,4,2], [6,3,5,4,2,1]]
    assert total == 4095
    print("fork parents", total, "spacing", rows, "C2 lifts", ts)


def switch():
    # Separate compact realization of the local hypotheses, not the
    # enormous common-K parametrization of the existence proof.
    def ev(i, j):
        return 2**i*3**j

    phase2 = {0: ev(987, 157), 17: ev(1235, 1), 13: ev(143, 689)}
    f, g = 11**17*17**288, 13**71*17**238
    base = [ev(162, 677), f, phase2[0], g, phase2[0], f, ev(574, 417), g]
    for u, v in phase2.items():
        assert v % 197 == 16*pow(2, 60*u, 197) % 197
    assert [a % 197 for a in base] == H and min(base+list(phase2.values())) > 42
    primes = (2, 3, 11, 13, 17)
    for a in base+list(phase2.values()):
        assert prod(p**order(a, p) for p in primes) == a
    # Check the residue automaton independently of possible input lifts.
    for start, u, end in [(93, 0, 165), (165, 0, 195), (195, 17, 195), (195, 13, 165)]:
        h = base + [base[0]]
        h[2] = phase2[u]
        x = start
        for j, (a, r) in enumerate(edges(h)):
            assert (2*x+r) % 197 == 0 if start == 93 and j == 0 else (2*x+r) % 197 != 0
            x = (x*x+x*r)*pow(a, 195, 197) % 197
            assert x
        assert x == end
    # Two actual CRT seeds: a hold then return, and a hold without return.
    for last in (13, 17):
        h = base*5
        h[18], h[26] = phase2[17], phase2[last]
        x, m = ((197-f)*pow(2, -1, 197**2)) % 197**2, 197**2
        assert x % 197 == 93
        for p in primes:
            # Prescribe a unit exit even at the terminal odd division.
            vals, modulus = ({1}, p)
            for chain in reversed(segments(p, h, 32)):
                vals, modulus = pull(p, chain, (vals, modulus), False)
            v, = vals
            x = merge(x, m, v, modulus)
            m *= modulus
        seed = x+m
        hit, states = replay(seed, h, 32, prod(primes)*197**2, True)
        assert hit == [0] and states == [93, 165, 195, 195, 165 if last == 13 else 195]
        print("CRT seed bits", seed.bit_length(), "hits", hit, "cuts", states)


def capture_and_units(seed):
    assert sum(Fraction(a, r) for a, r in edges(H+[8])) == Fraction(2439, 286)
    assert 2439 % 13 and sum(range(13)) == 6*13 and 2*2 == 2+2
    base = 63081551245
    other = 362129395029389
    assert other-base == 134*176*123904**2 and order(other, 13) == 3
    for x in (base, other):
        y = x
        for i, (a, r) in enumerate(edges(H+[8])):
            assert gcd(y, 22) == 1
            if i == 3:
                assert (y % 13 == 0) == (x == other)
            y, rem = divmod(y*y+r*y, a)
            assert not rem
        z = Fraction(y-x, x*x)
        assert z.denominator == (1 if x == base else 13)
        if x == other:
            assert z.numerator % 13 == 3
    # "following l agree" requires a maximal run for equality.
    x, m, word = 129809, 13**6, []
    for i, (a, r) in enumerate(edges(H*4)[:24]):
        if i % 4 == 0:
            word.append(x % 13)
        if a == 13:
            assert (x+r) % 13 == 0
            m //= 13
            x = x*((x+r)//13) % m
        else:
            x = x*(x+r)*pow(a, -1, m) % m
        if i == 7:
            assert order(x+129809+11, 13) == 3
    assert word == [4,9,11,9,11,6]
    # Full normalized lap polynomial evaluated by Horner-style row steps.
    def dynamics(phase, mod):
        return [(c.numerator*pow(c.denominator, -1, mod)) % mod
                for a, r in edges((H*2)[phase:phase+9])
                for c in [Fraction(13*a, r)]]

    table = {0: 0}
    for x in range(1, 13):
        y = x
        for length in range(1, 14):
            for c in dynamics(0, 13):
                y = (y+c*y*y) % 13
            if y == 0:
                table[x] = length
                break
    times = [table[x] for x in range(1, 13)]
    assert times == [5,4,5,1,4,2,2,3,3,2,2,4]
    for phase, h in product(range(8), (1, 2, 3)):
        mod = 13**(2*h+5)
        coeff = dynamics(phase, mod)
        assert sum(coeff) % mod == 2439*pow(22, -1, mod) % mod
        for x in range(13**h, 13**(h+1), 13**h):
            y = x
            for s in range(1, (2197 if h == 1 else 169)+1):
                for c in coeff:
                    y = (y+c*y*y) % mod
                e = order(H[phase], 13)
                v = order(y-x, 13)
                assert v == 2*h+order(s, 13)
                assert v-2*h-1-e == order(s, 13)-1-e
    print("pair denominators 1,13; capture", times, "lift through 13^3 at h=1")
    # Exact integer secants without constructing 2^32-bit values.
    for p, loss in ((2,10), (11,2), (13,2)):
        for s in (1, 2):
            for phase in range(8):
                u = s*loss+9
                target = p**(u+2)
                h = (H*4)[:phase+8*s+1]
                mod = target*prod(p**order(a, p) for a in h[:-1])
                b = seed % mod
                for a, r in edges(h[:phase+1]):
                    part = p**order(a, p)
                    assert (b+r) % part == 0
                    mod //= part
                    b = b*((b+r)//part)*pow(a//part, -1, mod) % mod
                results = []
                for x in (b, b+p**u):
                    y, m = x, mod
                    for a, r in edges(h[phase:]):
                        part = p**order(a, p)
                        assert y % p and (y+r) % part == 0
                        m //= part
                        y = y*((y+r)//part)*pow(a//part, -1, m) % m
                    assert m == target
                    results.append((y, (y-x)*pow(x*x, -1, m) % m))
                for v, w in zip(*results):
                    assert order(v-w, p) == u-s*loss


def c2():
    x = WITNESS
    cuts, labels = [x], []
    for i in range(16):
        a = H[i%8]
        n = 2*((x+a-1)//(2*a))+1
        r = a*n-x
        assert gcd(a, x) == 1 and r == H[(i+1)%8] and gcd(r, x*n) == 1
        assert (n-2)*a < x < n*a
        labels.append(n)
        x *= n
        cuts.append(x)
    assert gcd(prod(labels[:-1]), 286) == 1 and gcd(labels[-1], 26) == 1
    assert labels[-1] % 121 == 110 and 13*(labels[-1]//11)-cuts[-2] != 8
    assert x.bit_length() == 2043003 and x % 11 == 0
    assert [b % 13 for b in cuts[::4]] == [4,6,11,6,12]
    qs = []
    for i in range(9):
        factor = prod(labels[i:i+8])
        q, rem = divmod(factor-1, cuts[i])
        assert not rem and cuts[i]+cuts[i]**2*q == cuts[i+8]
        qs.append(q)
    assert (x-WITNESS) == WITNESS**2*(qs[0]+(1+WITNESS*qs[0])**2*qs[8])
    print("C2 bits", x.bit_length(), "n15 mod 121", labels[-1] % 121, "composition OK")


def reflection():
    # Deflate without division by x. Track f(x)=L*x+Q*x^2.
    def pair(x, i, s, p):
        lin, q = 1, 0
        for a, r in edges((H*6)[i:i+8*s+1]):
            inv = pow(a, -1, p)
            q = ((lin+x*q)**2+r*q)*inv % p
            lin = lin*r*inv % p
        assert lin == 1
        return (x+x*x*q) % p, q

    totals, clean = [0]*4, [0]*4
    for p in range(17, 200):
        if any(p % t == 0 for t in range(2, p)):
            continue
        for i, (a, r) in enumerate(edges(H+[8])):
            for z in range(p):
                b = (-z-r) % p
                y = z*(z+r)*pow(a, -1, p) % p
                period = None
                for s in range(1, 5):
                    t, qz = pair(z, i, s, p)
                    u, qb = pair(b, i, s, p)
                    v, qy = pair(y, i+1, s, p)
                    assert t == u and (a*qz*qb-qy) % p == 0
                    if not z or not b or z == b or t != z or period:
                        continue
                    period = s
                    totals[s-1] += int(p <= 97)
                    assert qb and v == y
                    assert all(pair(y, i+1, j, p)[0] != y for j in range(1, s))
                    # Test forward transport to precision p^4 only when
                    # every secant around this particular cycle is a unit.
                    m = p**4
                    cycle = edges((H*6)[i:i+8*s+1])
                    x = z
                    for A, R in cycle:
                        if (2*x+R) % p == 0:
                            break
                        x = x*(x+R)*pow(A, -1, m) % m
                    else:
                        if s == 4 and not clean[3]:
                            print('first clean period 4: p,phase,z', p, i, z)
                        clean[s-1] += 1
                        scale = gcd(x-z, m)
                        w = -z-r  # exact reflection, not its residue mod p
                        for A, R in cycle*2:
                            x, w = [(l*l+l*R)*pow(A, -1, m) % m for l in (x, w)]
                            assert gcd(x-w, m) == scale
        if p == 157:
            for i, r in enumerate(H[1:]+H[:1]):
                critical = -r*pow(2, -1, p) % p
                assert all(pair(critical, i, s, p)[0] != critical for s in range(1, 5))
        if p == 97:
            assert clean == [112,64,24,0]
            print("clean through 97", clean)
    assert totals == [140,79,70,62] and min(clean)
    ds = []
    for s in range(1, 17):
        ds.append(256**s-2-sum(v for j, v in enumerate(ds, 1) if s % j == 0))
    assert ds[:2] == [254, 65280] and min(ds) >= 3
    print("periods", totals, "noncritical transport through 199", clean)


def additive():
    # Exhaust small reduced starts, including fees and cancellations.
    comparisons = paid = joint = 0
    for a0 in range(2, 32):
        for b0 in range(3*a0+1, 3*a0+31):
            if not b0 % 2 or gcd(a0, b0) != 1:
                continue
            a, b = a0, b0
            records = []
            while a > 1 and len(records) < 6:
                r = (a-b) % (2*a)
                n = (b+r)//a
                g = gcd(b*b, r)
                D = b+a*n
                assert 0 < r < 2*a and n % 2 and n*n % g == 0
                assert g == gcd(r, b*n) and gcd(a, r) == 1
                paid += int(g > 1)
                records.append((a,b,r,n,g,D))
                a, b = r//g, b*n//g
                assert gcd(a,b) == 1
            for i, (a,b,r,n,g,D) in enumerate(records[:-1]):
                an, bn, rn, nn, _, _ = records[i+1]
                assert (b*b+a*g*rn) % r == 0
                assert a*(n*n//g)+rn == an*(n+nn)
                u, v = -r*r, 4*a*g
                assert v*bn-u == D*D
                for j in range(i+1, len(records)):
                    A,B,R,L,G,E = records[j]
                    assert (B*v-u) % (D*D) == 0
                    assert u+R*v and 2*u+R*v
                    assert (u+R*v) % gcd(L, D*D) == (2*u+R*v) % gcd(E, D*D) == 0
                    if j+1 < len(records):
                        common = gcd(D*D, R)
                        joint += int(common > 1)
                        assert (u*u+A*G*records[j+1][2]*v*v) % common == 0
                    u, v = u*(u+R*v), A*G*v*v
            # Propagate jets at infinity before taking any logarithm.
            slots = [(i, t, n if t == 1 else D)
                     for i, (a,b,r,n,g,D) in enumerate(records)
                     for t in (Fraction(1), Fraction(1,2))]
            kept = []
            for pos, (_, _, X) in enumerate(slots):
                rest = [z for k, (_, _, z) in enumerate(slots) if k != pos]
                overlap = gcd(X, prod(rest))
                assert prod(gcd(X,y) for y in rest) % overlap == 0
                kept.append(X//overlap)
            assert all(gcd(x,y) == 1 for x,y in combinations(kept,2))
            for (i,t,X), (j,s,Y) in combinations(slots, 2):
                comparisons += 1
                a,b,r,n,g,D = records[i]
                A,B,R,_,_,_ = records[j]
                m = 1 << (j-i)
                # normalized b_j = c*b^m*(1+u/b+v/b^2+...)
                c, u, v = Fraction(1), Fraction(0), Fraction(0)
                for k in range(i,j):
                    ak, _, rk, _, gk, _ = records[k]
                    extra = rk/c
                    u,v = (2*u+(extra if k == i else 0),
                           u*u+2*v+(extra*u if k == i else extra if k == i+1 else 0))
                    c = c*c/(ak*gk)
                u += s*R/c if m == 1 else 0
                v += s*R/c if m == 2 else 0
                first = u/m-t*r
                second = (v-u*u/2)/m+(t*r)**2/2
                if i == j:
                    assert first == (s-t)*r != 0
                elif t == 1:
                    assert first == -Fraction(r,2)
                else:
                    kappa = 4*s if m == 2 else 2
                    z = 8*second
                    assert first == 0 and z == kappa*a*g*records[i+1][2]-r*r
                    assert z.denominator == 1 and z % a != 0
                kx = Fraction(a) if t == 1 else Fraction(1,2)
                ky = Fraction(A) if s == 1 else Fraction(1,2)
                ratio = (B+s*R)/(c*(b+t*r)**m)
                U, V = gcd(X, 30), gcd(Y, 42)
                gamma = ky*V/(c*(kx*U)**m)
                assert ratio == gamma*(Y//V)/(X//U)**m
                # Nonvanishing in (12) is only a late-row claim.
                if b > 10000*a*m:
                    assert ratio != 1 and abs(ratio-1)*b < 16*m*a
    assert paid and joint
    print("slot jets", comparisons, "nonunit fee rows", paid, "nontrivial (11)", joint)


def run():
    charts()
    minima = minimum_checks()
    forks()
    capture_and_units(minima[-1])
    c2()
    reflection()
    additive()
    switch()
    print("R13-RT-O PASS: exact finite checks only")


if __name__ == "__main__":
    run()
