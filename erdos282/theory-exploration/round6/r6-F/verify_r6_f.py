# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Finite checks only. No floating point or third-party packages."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb


def val(x, p):
    assert x
    a = 0
    while x % p == 0:
        x //= p
        a += 1
    return a


def inv(x, m):
    return pow(x, -1, m)


def lift(G, dG, root, target, p, n):
    m = p**n
    x = root
    assert (G(x) - target) % p == 0
    width = 1
    while width < n:
        x = (x - (G(x)-target)*inv(dG(x), m)) % m
        width *= 2
    assert (G(x)-target) % m == 0
    return x


def switching():
    # A = -6P. Rows: 0 and 3 are affine, 1 is the nonlinear hit.
    p, n = 17, 11
    m = p**n

    def A(x):
        return x*(x-1)*(x-2)*(x-3)

    def dA(x):
        return 4*x**3-18*x**2+22*x-6

    def L(x):
        return A(p*x)//p * inv(-6, m) % m

    def H(x):
        return lift(L, lambda z: dA(p*z)*inv(-6, m), x % p, x, p, n)

    @lru_cache(None)
    def branch(r, y):
        z = lift(A, dA, r, A(p*y), p, n+1)
        if r in (0, 3):
            assert z % m == (p*y if r == 0 else 3-p*y) % m
        return z, dA(p*y)*inv(dA(z), m) % m

    assert dA(0) == -6 and dA(1) == 2
    assert F(22, -6)-F(-6, 2)*F(-2, 2) == F(-20, 3)
    for x in range(40):
        y = H(x)
        assert L(y) == x and H(L(x)) == x
        for r in (0, 1, 3):
            z, _ = branch(r, y)
            assert H(L(z)) == z % m
            # To divide by p, evaluate F using the exact lift z.
            assert (A(z)+6*p*x) % (p*m) == 0

    def word(W, y):
        d = 1
        for r in reversed(W):
            y, unit = branch(r, y)
            d = d*unit % m
        return y, d

    total = 0
    for exceptional in ({2, 4, 7}, {3, 6}, {2, 5, 8}):
        runs = 9
        choices = [(0, 1) if i in exceptional else (0, 3)
                   for i in range(runs)]
        no_hit = 0
        centers = set()
        for W in product(*choices):
            x, slope = word(W, 0)
            centers.add(x % p**runs)
            if 1 not in W:
                no_hit += 1
                z = 0
                for r in reversed(W):
                    z = p*z if r == 0 else 3-p*z
                assert x % m == z % m and 4*abs(z) < p**runs
            else:
                last = max(i for i, r in enumerate(W) if r == 1)
                gap = runs-1-last
                for y in (1, p, p+1):
                    _, t = word(W, y)
                    assert val(t-slope, p) == 1+gap+val(y, p)
                tail = W[last+1:]
                assert all(r in (0, 3) for r in tail)
            total += 1
        assert len(centers) == 2**runs
        assert no_hit == 2**(runs-len(exceptional))
    print("Switching: coded paths", total, "last-hit depth and no-hit counts")


def compression():
    # Condition on the last hit through a cutoff; the prefix up to it
    # is fixed. Attach forced zero letters to the NEXT random letter.
    p = 17
    cases = 0

    def compose(a, b):
        return a[0]+a[1]*b[0], a[1]*b[1]

    zero = (0, p)
    pair = (zero, (3, -p))
    forced_pair = tuple(compose(zero, w) for w in pair)
    for start, cut in product(range(4), range(5, 11)):
        stop = cut+3
        for mask in range(1 << (cut-start+1)):
            if mask & (mask << 1):
                continue
            forced = {start+j for j in range(cut-start+1) if mask >> j & 1}
            raw = [(zero,) if j in forced else pair for j in range(start, stop)]
            packed = [forced_pair if j-1 in forced else pair
                      for j in range(start, stop) if j not in forced]
            assert len(packed) >= stop-cut-1
            assert all(w[0][1] in (p, p*p) and w[1][1] == -w[0][1]
                       and abs(w[1][0]) % w[0][1] for w in packed)
            # Compare full laws on short runs and affine products
            # on fixed sign patterns for the longer runs.
            def outputs(blocks):
                if len(packed) <= 7:
                    patterns = product((0, 1), repeat=len(packed))
                else:
                    patterns = ([i % 2 for i in range(len(packed))],
                                [1]*len(packed), [0]*len(packed))
                law = Counter()
                for bits in patterns:
                    it = iter(bits)
                    A = (0, 1)
                    for block in blocks:
                        A = compose(A, block[next(it)] if len(block) == 2
                                    else block[0])
                    assert abs(A[1]) == p**(stop-start)
                    law[A] += 1
                return law
            assert outputs(raw) == outputs(packed)
            cases += 1
    # The two gap choices in (G), including floors.
    for n in range(256, 4097):
        for events in ((2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096),
                       (3, 11, 53, 190, 2111, 8800)):
            i = max(k for k in events if k < n//8)
            g = n//8-1-i if 16*i < n else i-1
            assert 20*g >= n and 4*(i+1+g) <= n
            assert not any(i < k <= i+g for k in events)
            assert sum(i < k < n for k in events) <= 5
    print("Forced-letter compression", cases, "and lacunary gaps")


def sign_law():
    # Work with twice the point, including half-integral dyadic terms.
    tests = 0
    for p in (2, 5, 17):
        for n in range(1, 10):
            mods = 2*p**n
            data = []
            D = 1
            while D % p**n:
                i = len(data)
                # a(+)=0, a(-)=a. Use alternating units and widths.
                a = 1+2*(i % 3)
                u = 1+p*(i % 2)
                data.append((D, a))
                D *= p**(1+i % 2)*u
            direct = Counter()
            for signs in product((1, -1), repeat=len(data)):
                e, x = 1, 0
                for (D, a), s in zip(data, signs):
                    x += D*e*a*(1-s)
                    e *= s
                direct[x % mods] += 1
            c = [-D*a for D, a in data]
            for j in range(1, len(data)):
                c[j-1] += data[j][0]*data[j][1]
            expanded = Counter((data[0][1]+sum(u*v for u, v in zip(c, eps)))
                               % mods for eps in product((1, -1), repeat=len(c)))
            assert direct == expanded
            tests += 1
    print("Cumulative orientation distributions", tests)


def weighted_taylor():
    cases = 0
    for p in (2, 3, 5):
        for q in (2, 4, 9):
            # The derivative has positive content q; use a k=p term as well.
            def D(x):
                return x+p**(q-val(2, p) if p == 2 else q)*x*x + (
                    p**(q-1)*x**p if p > 2 else p**q*x**3)

            def d(x):
                return 1+2*p**(q-1 if p == 2 else q)*x + (
                    p**q*x**(p-1) if p > 2 else 3*p**q*x*x)

            assert d(0) == 1
            for w in range(1, 5):
                u = w+1
                for v in (1, 2, 3):
                    n = u+q+w+v
                    for z, center, y in product(range(5), range(3), range(4)):
                        x0 = z + p**u*center
                        h = p**(u+v)*y
                        assert (d(x0)-d(z)) % p**(u+q) == 0
                        assert (D(x0+h)-D(x0)-d(z)*h) % p**n == 0
                        cases += 1
    # Full twisted 4th moment on a coset at p=2. A half-turn twist
    # reduces to an integer sign on each equal-sums quadruple.
    for w in range(1, 6):
        Q = 2**w
        data = (0, 1, 5, 8, 17)
        deltas = [a+b-c-d for a, b, c, d in product(data, repeat=4)
                  if (a+b-c-d) % Q == 0]
        twisted = sum(1-2*((k//Q) % 2) for k in deltas)
        assert 0 <= twisted <= len(deltas)
        if w == 3:
            assert twisted < len(deltas)
    print("Localized Taylor congruences", cases, "and twisted moments")


def adaptive_banks():
    # Binary width 1/2 branches x -> 2x, 1+4x. A state (z,t) has
    # known residues through t-1 and splits exactly at t.
    def kids(path):
        z, t = path
        return (z, t+1), (z+2**t, t+2)

    @lru_cache(None)
    def advance(path, goal):
        if path[1] >= goal:
            return ((path, F(1)),)
        return tuple((end, mass/2) for nxt in kids(path)
                     for end, mass in advance(nxt, goal))

    def expose(bank, goal):
        for pair in product(*(advance(path, goal) for path in bank)):
            (x, a), (y, b) = pair
            yield (x, y), a*b

    def residue(bank):
        return sum(x for x, t in bank)

    def modal(bank):
        counts = Counter(t for x, t in bank)
        return min(counts, key=lambda t: (-counts[t], t))

    boundaries = set()

    @lru_cache(None)
    def pay(A, B, d, w):
        if d >= w:
            return F(1)
        assert min(t for z, t in A) == d
        assert (residue(A)-residue(B)) % (2**d) == 0
        ans = F(0)
        for B1, b in expose(B, d+1):
            target = modal(B1)
            assert d < target <= d+4
            boundaries.add(target-d)
            for B2, c in expose(B1, target):
                end = min(target, w)
                good = F(0)
                for A1, a in expose(A, end):
                    if (residue(A1)-residue(B2)) % 2**end == 0:
                        good += a
                        ans += a*b*c*pay(B2, A1, end, w)
                # One paying split alone gives a uniform first bit.
                assert good <= F(1, 2)
        return ans

    start = ((0, 0), (0, 0))
    for w in range(1, 8):
        direct = Counter()
        for bank, mass in expose(start, w):
            direct[residue(bank) % 2**w] += mass
        exact = sum(x*x for x in direct.values())
        assert pay(start, start, 0, w) == exact
    assert boundaries == {1, 2}
    print("Adaptive banks: exact depth-7 sum match", exact,
          "boundary increments", sorted(boundaries))


def rank_tests():
    # mod 3, basis 1,i in the unramified quadratic with i^2=-1
    # and 1,pi in the ramified quadratic with pi^2=3.
    vec = list(product(range(3), repeat=2))

    def annihilator(S):
        x, y = S[0]
        return [(a, b) for a, b in vec
                if all((a*(u-x)+b*(v-y)) % 3 == 0 for u, v in S)]

    zero = [(0, 0)]
    thin = [(0, 0), (1, 0), (0, 1)]
    assert annihilator(thin) == zero
    assert annihilator(thin[:2]) == [(0, i) for i in range(3)]
    # An admissible ramified chart need not be affine modulo p.
    count = 0
    for lifts in product(range(3), repeat=2):
        S = [(a, (lifts[a]+(1-2*a)*b) % 3) for a, b in
             product(range(2), repeat=2)]
        for u, t, r in product((1, 2), range(3), range(3)):
            # x -> (u+t*pi)x + pi*r*x^2
            image = [(u*a % 3, (u*b+t*a+r*a*a) % 3) for a, b in S]
            assert annihilator(image) == zero
            count += 1
    # All nontrivial residual functionals must see some difference.
    # With only the first layer, a whole line can be invisible.
    for p, e in product((2, 3, 5, 7), range(1, 10)):
        h = e//(p-1)+1
        assert p*h > e+h
        for j in range(2, p):
            assert e+j*h > e+h
    print("Rank: ramified lifted charts", count, "and subfield obstruction")


def quadratic():
    p, N = 5, 10
    mod = p**N

    def G(i, x):
        return (1+5*i)*(x-i)*(x-i-1)+25*(x**3+(1+i)*x+2)

    def dG(i, x):
        return (1+5*i)*(2*x-2*i-1)+25*(3*x*x+1+i)

    @lru_cache(None)
    def step(i, bit, y):
        z = lift(lambda x: G(i, x), lambda x: dG(i, x),
                 i+bit, p*y, p, N)
        return z, inv(dG(i, z), mod)

    def word(W, start, y):
        slope = 1
        for j in reversed(range(len(W))):
            y, d = step(j+start, W[j], y)
            slope = slope*d % mod
        return y, slope

    tests = 0
    samples = (0, 1, 6, 26)
    for i in range(5):
        for W in product(range(2), repeat=i+2):
            T = tuple(1-v for v in W)
            ratio = [word(W, 0, y)[1]*inv(word(T, 0, y)[1], mod) % mod
                     for y in samples]
            for a in range(len(samples)):
                for b in range(a):
                    assert val(ratio[a]-ratio[b], p) == (
                        2+val(samples[a]-samples[b], p))
                    tests += 1
    counts = []
    for m in range(1, 7):
        words = list(product(range(2), repeat=m))
        coll = 0
        for V in words:
            z, _ = word(V, m, 0)
            freq = Counter(word(W, 0, z)[1] % p**m for W in words)
            coll += sum(a*a for a in freq.values())
        prob = F(coll, 2**(3*m))
        assert prob <= F(2*m, 2**m)
        counts.append(prob)
    D = F(p*sum(comb(10, 5+j) for j in range(-5, 6) if j % p == 0),
          4**5)
    assert D == F(635, 512)
    m = 100
    assert (2*m)**20*635**(20*m)*5**(3*m+2) <= 1024**(20*m)
    assert (m+1)**20*635**20*5**3 <= m**20*1024**20
    print("Quadratic jet differences", tests, "collision masses",
          " ".join(map(str, counts)), "D", D, "threshold", 3*m)


def guards():
    # A flat second jet, two simple residue roots. Compute a pair using
    # the exact normalized slopes, not the individual curvature test.
    p, d, E = 7, 4, 1
    G = lambda x: x**4-2*x**3+x
    dG = lambda x: 4*x**3-6*x*x+1
    assert [x for x in range(p) if G(x) % p == 0] == [0, 1]
    assert all(12*x*x-12*x == 0 for x in (0, 1))
    k = 1
    while 2**k <= p*(p-1):
        k += 1
    T, D = E*k, d**k
    S = E*sum(d**j for j in range(k))
    ell = T+2*S+1
    M = ell+T*(D+ell)
    B = 2*M+2
    a = (2*B).bit_length()
    b0 = 2*B*(1+E*a)
    assert 2**(a-1) <= 2*B < 2**a
    assert (k, T, D, S) == (6, 6, 4096, 1365)
    N = 28
    m = p**N

    def word(W, y):
        slope = 1
        for bit in reversed(W):
            y = lift(G, dG, bit, p*y, p, N)
            slope = slope*inv(dG(y), m) % m
        return y, slope

    seen = {}
    pairs = []
    for W in product(range(2), repeat=k):
        z, unit = word(W, 0)
        key = unit % (p*p)
        if key in seen:
            V = seen[key]
            y, other = word(V, 0)
            u = unit*inv(other, m) % m
            c = (z-u*y) % m
            assert u % p**2 == 1 and val(z-y, p) < k
            # A^p^s step, including slope exactly 1 at finite precision.
            r = min(val(c, p) if c else N, val(u-1, p) if u > 1 else N)
            v, t = u, c
            for s in range(1, 7):
                t = t*sum(pow(v, j, m) for j in range(p)) % m
                v = pow(v, p, m)
                h = min(val(t, p) if t else N, val(v-1, p) if v > 1 else N)
                assert h == r+s
            deltas = [(word(W, x)[1]-u*word(V, x)[1]) % m
                      for x in (1, 2, 3, 4)]
            assert any(deltas)
            depth = min(val(z, p) for z in deltas if z)
            assert depth <= B
            pairs.append(depth)
        else:
            seen[key] = W
    assert len(pairs) >= 2**k-p*(p-1)
    print("Flat quartic: pairs", len(pairs), "sample depths",
          sorted(set(pairs)), "B", B, "b0", b0)


def markov_bridges():
    beta, E, L0, N = F(1, 4), 2, 3, 2
    P = ((1-beta, beta), (F(1, 3), F(2, 3)))

    def weight(w):
        q = F(1)
        for i, j in zip(w, w[1:]):
            q *= P[i][j]
        return q

    words = list(product(range(2), repeat=L0))
    pair = ((0, 0, 1), (0, 1, 1))
    for a, b, c in product(range(2), repeat=3):
        paths = {(x, y): (a,) + x + (b,) + y + (c,)
                 for x in words for y in words}
        mass = {k: weight(w) for k, w in paths.items()}
        total = sum(mass.values())
        left = {x: sum(mass[x, y] for y in words)/total for x in words}
        right = {y: sum(mass[x, y] for x in words)/total for y in words}
        assert all(q/total == left[x]*right[y] for (x, y), q in mass.items())
        for law in (left, right):
            u, v = map(law.get, pair)
            assert min(u, v) >= beta**(L0+1)
            assert u/v == weight(pair[0])/weight(pair[1])
            assert min(u, v)/(u+v) >= beta**L0/2
        assert len({len(w)+sum(w) for w in paths.values()}) <= (E-1)*L0*N+1

    # m=6, a=36: both logarithms are log 8, in (2, 3) since 5/2 < e < 11/4.
    m, c2 = 6, F(1, 2)
    for log8 in (F(2), F(3)):  # lower endpoint is worst for both inequalities
        x = 1 + log8
        assert log8 > c2*m/x
        assert m/x < log8/c2
    print("Markov bridges: 8 outside classes passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    markov_bridges()
    switching()
    compression()
    sign_law()
    weighted_taylor()
    adaptive_banks()
    rank_tests()
    quadratic()
    guards()
    print("All finite exact checks passed.")

