# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Finite checks for R6-A. Run with assertions enabled, no file I/O."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb, gcd

assert __debug__
SIG = (-1, 1)


@lru_cache(None)
def branch(q, A, s, y, m):
    """Root in s mod q by the quadratic equation, not the expansion."""
    z = s % q
    b = q
    while b < m:
        v = A * z * z - q * y * z + q - A
        assert v % b == 0
        digit = (-v // b * pow(2 * A * z - q * y, -1, q)) % q
        z += b * digit
        b *= q
    assert b == m
    assert (A * z * z - q * y * z + q - A) % m == 0
    return z


def word(q, A, w, y, m):
    for s in reversed(w):
        y = branch(q, A, s, y % m, m)
    return y % m


def normalized(q, A, w, z):
    scale = q ** len(w)
    m = scale * q**2
    delta = (word(q, A, w, z, m) - word(q, A, w, 0, m)) % m
    assert delta % scale == 0
    return delta // scale


def slope(q, A, w, z, m):
    # w_s'(y)/q = w_s(y)/(2 A w_s(y) - q y)
    c = 1
    for s in reversed(w):
        x = branch(q, A, s, z, m)
        c = c * x * pow(2 * A * x - q * z, -1, m) % m
        z = x
    return c


def sumcounts(digits, k, m):
    counts = Counter({0: 1})
    for _ in range(k):
        nxt = Counter()
        for a, b in counts.items():
            for x in digits:
                nxt[(a + x) % m] += b
        counts = nxt
    return counts


def cut(q, A, k, target, N, b):
    # Enumerate the actual word products, pruning by the residue rule.
    d = pow(2 * A, -1, q)
    tables = [{w: word(q, A, w, 0, q**(n+1))
               for w in product(SIG, repeat=n)} for n in range(N+1)]
    levels = [0] * (N+1)

    def visit(P, n):
        levels[n] += 1
        delta = target - sum(tables[n][w] for w in P)
        assert delta % (q**n) == 0
        if n == N:
            return F(1)
        j = ((k + delta // q**n * pow(d, -n, q)) * pow(2, -1, q)) % q
        total = F(0)
        for r in range(j, k+1, q):
            for plus in combinations(range(k), r):
                child = tuple(w + (1 if i in plus else -1,)
                              for i, w in enumerate(P))
                total += visit(child, n+1)
        assert total > 0
        return min(F(1), total / b)

    return visit(((),)*k, 0), levels


def jets(q, A):
    m = q*q
    d = pow(2*A, -1, m)
    C = branch(q, A, 1, 0, m)
    for n in range(1, 6):
        for w in product(SIG, repeat=n):
            h = sum(x*y for x, y in zip(w, w[1:]))
            for z in range(-q, q+1):
                expected = d**n * ((1 + q*d*h)*z +
                                    w[-1]*q*d*pow(2*C, -1, m)*z*z)
                assert normalized(q, A, w, z) == expected % m
    # Every labelled pair of consecutive sign columns at q=9,
    # modulo simultaneous row permutations, via a multiset of rows.
    pairs = list(product(SIG, repeat=2))
    inc = [(normalized(q, A, w, C)-normalized(q, A, w, -C)) % m
           for w in pairs]
    start = [(word(q, A, w, 0, q**4)) for w in pairs]
    seen = set()
    for i in range(q+1):
        for j in range(q+1-i):
            for l in range(q+1-i-j):
                cnt = [i, j, l, q-i-j-l]
                h = (1+d*(i-j-l+cnt[3])) % q
                S = sum(c*w[1] for c, w in zip(cnt, pairs))
                delta = sum(c*a for c, a in zip(cnt, inc)) % m
                assert delta == 2*C*q*d*d*h % m
                seen.add((S % q == 0, h == 0))
                # E targets: vary the entire next free carry.
                center = sum(c*a for c, a in zip(cnt, start))
                for carry in range(q):
                    target = center + q**3*carry
                    saved = []
                    for s in SIG:
                        new = sum(c*word(q, A, w+(s,), 0, q**4)
                                  for c, w in zip(cnt, pairs))
                        assert (target-new) % q**3 == 0
                        E = (target-new) % q**4 == 0
                        hp = (h+d*s*S) % q
                        if not E or hp:
                            saved.append(1 if E else 2)
                    if S % q:
                        assert sum(saved) >= 2
                    elif h:
                        assert len(saved) == 2 and sum(saved) >= 3
    assert len(seen) == 4
    print("second jet and E pruning", q, A, "all four regimes")


def collisions(q, A, n):
    words = list(product(SIG, repeat=n))
    m = q**n
    total = 0
    for v in words:
        z = word(q, A, v, 0, m)
        mult = slope(q, A, v, 0, m)
        hist = Counter(slope(q, A, u, z, m)*mult % m for u in words)
        total += sum(c*c for c in hist.values())
    result = F(total, 2**(3*n))
    assert result <= F(n+1, 2**n)
    print("slope collision", (q, A, n), result)


def rational():
    for q in (9, 25, 49):
        for k in range(q-2, q+4):
            counts = sumcounts(SIG, k, q)
            assert len(counts) == min(k+1, q)
            if k == q-2:
                assert set(range(q))-counts.keys() == {0}
            else:
                assert min(counts.values()) >= 2**(k-q+1)
            if k == q-1:
                assert counts[k % q] == counts[-k % q] == 1
        if q == 9:
            jets(q, q-1)
        else:
            collisions(q, q-1, 4)
        r = (q*q+2)//3
        moment = F(q*sum(comb(2*r, r+j) for j in range(-(r//q)*q, r+1, q)),
                   2**(2*r))
        assert 1 < moment < F(13, 12)
    D = F(13, 12)
    assert D**4/2 < (2-D)**3
    term = series = F(1)
    for i in range(1, 13):
        term *= F(13, 4*i)
        series += term
    assert series > 25
    q = 9
    jets(q, 5)
    for A, second in ((8, 38), (5, 11)):
        collisions(q, A, 6)
        N = 4
        m = q**N
        digits = [word(q, A, w, 0, m) for w in product(SIG, repeat=N)]
        assert len(set(digits)) == 2**N
        small = sumcounts(digits, q-1, m)
        assert len(small) == m
        assert all(small[(q-1)*x % m] == 1 for x in digits)
        assert sum(v == 1 for v in small.values()) == len(digits)
        assert small[0] >= 2**(N*4)
        nonfixed = branch(q, A, 1, -1, q**6)
        assert nonfixed % q == 1 and nonfixed % m in digits and nonfixed % m < m-1
        for x in (1, nonfixed):
            value, sizes = cut(q, A, q-1, (q-1)*x, 6, F(2))
            assert sizes == [1]*7 and value == F(1, 64)
        alt = branch(q, A, -1, 1, q**6)
        value, sizes = cut(q, A, 8, 3+5*alt, 6, F(2))
        assert sizes == [1]+[56]*6 and value == F(7, 8)
        big = sumcounts(digits, q, m)
        assert len(big) == m
        assert all(big[q*x % m] >= 2**N for x in digits)
        for x in (1, nonfixed):
            value, sizes = cut(q, A, q, q*x, 3, F(3))
            assert sizes[:3] == [1, 2, second]
            assert sizes[-1] == sum(big[q*x % (q**3) + t*q**3]
                                    for t in range(q)) // 2**q
            print("q diagonal", A, "fixed" if x == 1 else "nonfixed",
                  sizes, "cut at 3", value)
        print("depth 4 compatible product ranges", A,
              (min(small.values()), max(small.values())),
              (min(big.values()), max(big.values())))


def acyclic(vertices, edges):
    live = set(vertices)
    while live:
        nxt = {i for i, j in edges if i in live and j in live}
        if nxt == live:
            return False
        live = nxt
    return True


def cycle_test(p, A, L, D):
    def encode(w):
        return sum(x*p**i for i, x in enumerate(w))
    blocks = {encode(w): w for w in product(D, repeat=L)}
    marks = set()
    for eps in SIG:
        if eps < 0 and not {min(D)+max(D)-x for x in D} == D:
            continue
        for b in range(-p**L, 2*p**L):
            vals = {b+eps*x for x in A}
            if vals <= blocks.keys():
                marks.update(vals)
    edges = [(w[:-1], w[1:]) for x, w in blocks.items() if x not in marks]
    return acyclic(product(D, repeat=L-1), edges), marks


def cover_cost(Y, p, n, signed):
    # Solve the complete finite set-cover problem on a small projection.
    m = p**n
    U = SIG if signed else [x for x in range(m) if x % p]
    masks = {1 << x for x in Y}
    for a in range(1, n):
        for u in U:
            base = {p**a*u*x % m for x in Y}
            for b in range(m):
                T = {(x+b) % m for x in base}
                if T <= Y:
                    masks.add(sum(1 << x for x in T))

    @lru_cache(None)
    def cost(mask):
        if not mask:
            return 0
        return 1+min(cost(mask & ~s) for s in masks if s & (mask & -mask))
    return cost(sum(1 << x for x in Y))


def decimation():
    # Source: translated ternary Cantor code; actual integer carries.
    D = {0, 1}
    def image(j, k, n):
        return {sum(((x // 3**(j+i*k)) % 3)*3**i for i in range(n))
                for w in product(D, repeat=j+(n-1)*k+1)
                for x in [2+sum(a*3**i for i, a in enumerate(w))]}

    for j, initial in enumerate(({0, 2}, {0, 1, 2}, D)):
        ok, marks = cycle_test(3, initial, 1, D)
        assert ok == (j == 2)
        assert marks == (D if ok else set())
        costs = []
        for n in range(1, 5):
            Y = image(j, 2, n)
            assert Y == {a+sum(x*3**(l+1) for l, x in enumerate(w))
                         for a in initial for w in product(D, repeat=n-1)}
            assert Y == image(j, 3, n)
            costs.append(cover_cost(Y, 3, n, True))
            if j == 1:
                assert cover_cost(Y, 3, n, False) == len(Y)
        # A final digit can wrap without needing to match its carry.
        assert costs == ([2, 2, 4, 8], [3, 6, 12, 24], [2]*4)[j]
        print("signed cover costs, offset", j, costs)
    # A mark avoiding cycle, and an acyclic complement at L=2.
    assert not cycle_test(3, {0, 4}, 2, D)[0]
    assert cycle_test(3, {0, 1}, 2, D)[0]

    # Period four: two distinct states per phase. Next state records
    # parity of the emitted digit; all alphabets include both parities.
    digits = ((0, 1), (1, 2, 3), (0, 1, 2, 3), (0, 1, 2))
    E = {(i, b): [(d, ((i+1) % 4, d % 2)) for d in digits[i]]
         for i in range(4) for b in range(2)}

    def skip(states, length):
        for _ in range(length):
            states = {v for u in states for _, v in E[u]}
        return states

    for j in range(8):
        for k in range(1, 13):
            states = skip({(0, 0)}, j)
            labels = {(): states}
            period = 4//gcd(k, 4)
            for _ in range(period):
                new = {}
                for prefix, S in labels.items():
                    for u in S:
                        for d, v in E[u]:
                            new.setdefault(prefix+(d,), set()).update(skip({v}, k-1))
                labels = new
            expected = 1
            for phase in range(j % gcd(k, 4), 4, gcd(k, 4)):
                expected *= len(digits[phase])
            assert len(labels) == expected
    print("periodic phase products", 8*12)


def block_tests():
    # Adversarial target selection for the affine contrast.
    q, k, m = 9, 9, 2
    B = q**m
    blocks = sumcounts(SIG, k, 2*k+1)
    signed = {x if x <= k else x-2*k-1: v for x, v in blocks.items()}
    carries = Counter({0: 1})
    for _ in range(8):
        terms = Counter()
        for c, mass in carries.items():
            for a, u in signed.items():
                for b, v in signed.items():
                    terms[c+a+q*b] += mass*u*v
        counts = Counter()
        for x, mass in terms.items():
            counts[x % B] += mass
        assert len(counts) == B
        y = min(counts, key=counts.get)
        assert counts[y]*B < sum(carries.values())*2**(k*m)
        carries = Counter({(x-y)//B: v for x, v in terms.items() if x % B == y})
        assert max(map(abs, carries)) <= 1+F(k, q-1)
    # Compare sampling on an inverse tree against direct forward survivor tests.
    A, n, p = 8, 5, 3
    m = q**n
    inverse = {word(q, A, w, 0, m) for w in product(SIG, repeat=n)}
    direct = set()
    for start in range(m):
        z, precision = start, m
        for _ in range(n):
            if z % q not in (1, q-1):
                break
            z = ((A*z+(q-A)*pow(z, -1, precision)) % precision)//q
            precision //= q
        else:
            direct.add(start)
    assert inverse == direct
    for j in range(5):
        for stride in range(1, 8):
            def sample(x):
                return tuple((x//p**h) % p for h in range(j, 2*n, stride))
            projected = Counter(map(sample, direct))
            for prefix in product(SIG, repeat=2):
                base = word(q, A, prefix, 0, q**2)
                left = Counter(sample(x) for x in direct if x % q**2 == base)
                right = Counter(sample(word(q, A, prefix+w, 0, m))
                                for w in product(SIG, repeat=n-2))
                assert left == right and left <= projected
    print("affine carry blocks 8 and sparse prefix tests 140")


def fourier_identities():
    # Check the block factorization as an identity of counts of phase
    # exponents before any complex evaluation, and lower-frequency peeling.
    p = 3
    for j, k, t in ((0, 2, 3), (1, 3, 2), (2, 2, 2)):
        n = j+(t-1)*k+1
        m = p**n
        for a in product(range(p), repeat=t):
            fixed = dict(zip(range(j, n, k), a))
            X = [x for x in range(m)
                 if all(x//p**r % p == d for r, d in fixed.items())]
            assert len(X)*p**t == m
            for h in (1, 2, 3, 9, m-1):
                phases = Counter({0: 1})
                for i in reversed(range(n)):
                    alphabet = (fixed[i],) if i in fixed else range(p)
                    nxt = Counter()
                    for x, c in phases.items():
                        for d in alphabet:
                            nxt[(x+h*d*p**i) % m] += c
                    phases = nxt
                assert phases == Counter(h*x % m for x in X)
                if h % p == 0:
                    Y = [x for x in range(m)
                         if all(x//p**r % p == d for r, d in fixed.items()
                                if r < n-1)]
                    assert Counter(h*y % m for y in Y) == Counter(
                        {x: p*c for x, c in phases.items()})
    for p in (3, 5):
        for v in range(2, 7):
            for u in range(1, v):
                assert gcd(1-p**(v-u), p**v) == 1
                for x in range(p**v):
                    z = 2*x**2+x
                    assert ((z % p**v) - p**(v-u)*(z % p**u)) % p**v == (
                        z*(1-p**(v-u))) % p**v
    print("digit masks and Weyl cross terms passed")


if __name__ == "__main__":
    rational()
    decimation()
    block_tests()
    fourier_identities()
    print("R6-A finite assertions passed")

