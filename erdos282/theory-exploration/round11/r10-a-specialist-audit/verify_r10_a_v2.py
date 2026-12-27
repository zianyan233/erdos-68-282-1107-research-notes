# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""R10-A-V2. Independent finite falsifiers, not a proof of any limit."""
from array import array
from collections import Counter
from fractions import Fraction as Rat
from functools import lru_cache
from itertools import product
from math import gcd, prod


def require(truth, case):
    if not truth:
        raise ArithmeticError(case)


SIGNS = (-1, 1)


def words(n):
    return list(product(SIGNS, repeat=n))


def rational_signal():
    # Stay at depth seven. Propagate divided differences, not guarded quotients.
    q = 9**7
    u = 9 * pow(10, -1, q) % q

    def root(x):
        a = (1 + (u*x)**2) % q
        r = pow(a, (q//9 + 1)//2, q)
        require(r % 9 == 1 and r*r % q == a, "principal root")
        return r

    def output(w, sign):
        x = 0
        for s in w:
            x = (u*x + s*root(x)) % q
        y, z = 0, x
        for _ in range(7):
            a, b = root(x), root(y)
            z = z * (1 + sign*u*(x+y)*pow(a+b, -1, q)) % q
            x, y = (u*x+sign*a) % q, (u*y+sign*b) % q
        return z

    values = sorted(output(w, 1) for w in words(7))
    require(len(set(values)) == 128, "separation")
    require(values == sorted(-output(w, -1) % q for w in words(7)), "M1")
    # Count multisets once with multinomial weights. Fold the histogram down.
    hist = array("I", [0]) * q
    for i, x in enumerate(values):
        for j in range(i, 128):
            for k in range(j, 128):
                base = x + values[j] + values[k]
                if i == k:
                    tied, free = 1, 4
                elif i == j:
                    tied, free = 6, 12
                elif j == k:
                    tied, free = 4, 12
                else:
                    tied, free = 12, 24
                hist[(base+values[k]) % q] += tied
                for y in values[k+1:]:
                    hist[(base+y) % q] += free

    counts = [0]*8
    for n in range(7, 0, -1):
        require(sum(hist) == 16**n, "four-sum mass")
        counts[n] = sum(b*b for b in hist)
        if n > 1:
            q //= 9
            folded = array("I", [0]) * q
            for i, b in enumerate(hist):
                if b:
                    folded[i % q] += b
            require(all(x % 16 == 0 for x in folded), "fold multiplicity")
            hist = array("I", (x//16 for x in folded))
    require(counts[1:] == [70, 4900, 249328, 10141480, 349724824,
                           11058087568, 332353897048], "reported counts")
    prev, a = Rat(1), Rat(257, 250)
    for n in range(1, 8):
        energy = Rat(counts[n]*9**n, 256**n)
        print("A=5", n, counts[n], energy, energy-prev)
        require(energy > a**n and energy**25 > 2**n, "early obstruction")
        prev = energy
    require(a**25 < 2 and a**112 < prev < a**113, "threshold 113")
    require(2**111 < prev**25 < 2**112, "threshold 112")
    require(22060664220526986389 < prev*10**18 < 22060664220526986390,
            "decimal bracket")


# Deliberately asymmetric: B_s(z)=s+z+s*z^2/2+(2+s)*z^3+(1+s)*z^4.
def raw(d, modulus, w, x=0):
    for s in reversed(w):
        z = 9*d*x % modulus
        z2 = z*z % modulus
        twice = z2*(s+2*(2+s)*z+2*(1+s)*z2) % modulus
        x = (s+z+(twice+(twice % 2)*modulus)//2) % modulus
    return x


def identity(n):
    return (0, 1)+(0,)*(n-1)


@lru_cache(None)
def advance(d, U, s):
    # Polynomial Horner substitution U(B_s(z)) through degree n, then z=u*x.
    n = len(U)-1
    q = 9**n
    B = (s, 1, s*((q+1)//2), 2+s, 1+s)
    f = [0]*(n+1)
    for c in reversed(U):
        f = [sum(B[i]*f[k-i] for i in range(min(4, k)+1)) % q
             for k in range(n+1)]
        f[0] = (f[0]+c) % q
    return (0,)+tuple(f[k]*(9*d)**(k-1) % q for k in range(1, n+1))


def follow(d, U, w):
    for s in w:
        U = advance(d, U, s)
    return U


def evaluate(U, x):
    return sum(a*x**i for i, a in enumerate(U)) % (9**(len(U)-1))


def shape(U):
    q = 9**(len(U)-1)
    inv = pow(U[1], -1, q)
    return tuple(a*inv % q for a in U)


@lru_cache(None)
def principal_log(n, a):
    require(a % 9 == 1, "log domain")
    q, total = 9**n, 0
    for i in range(1, 2*n):
        unit = i
        while unit % 3 == 0:
            unit //= 3
        total -= ((1-a)**i // (i//unit)) * pow(unit, -1, q)
    return total % q


def correction(U, x):
    n = len(U)-1
    y = sum(i*a*x**(i-1) for i, a in enumerate(U) if i)
    return (principal_log(n, y % (9**n))-principal_log(n, U[1])) % (9**n)


def boundaries():
    for k in (4, 6):
        counts = Counter(sum(w) % 9 for w in words(k))
        require(counts[0] == max(counts.values()) and counts[1] == 0,
                "maximizer with residual 1")
        for n in range(1, 33):
            for m in range(1, n+1):
                lost = sum(m-sum(i <= t < i+m for i in range(n-m+1))
                           for t in range(n))
                require(lost == m*(m-1), "boundary")
    require((raw(1, 9**4, (1,), 1)+raw(1, 9**4, (-1,), -1)) % 9**4,
            "accidentally symmetric")
    print("Nonextendible one-step maxima: 6 and 20; boundary counts passed")


def ledger():
    # Pair of translates of one periodic sequence. Over a period the two
    # log increments sum to the same value; take a uniform phase, not iid rows.
    d, m, N = 2, 4, 127
    bit = [1 if (pow(3, i, 257) % 7) < 3 else -1 for i in range(N)]
    pair = [(bit[i], bit[(i+17) % N]) for i in range(N)]

    def F(P, V):
        if not P:
            return 0
        n = len(P)
        return sum(e*correction(follow(d, identity(n), w), raw(d, 9**n, v))
                   for e, w, v in zip((1, -1), zip(*P), zip(*V))) % (9**n)

    data, angle = [], 0
    for i in range(N):
        P = tuple(pair[t % N] for t in range(i-m, i))
        V = tuple(pair[t % N] for t in range(i, i+m))
        row = {}
        for a in range(m+1):
            p, v, c = P[m-a:], V[:a], angle % 9**a
            row['P', a], row['V', a], row['C', a] = p, v, c
            row['X', a], row['T', a] = (p, c), (c+F(p, v)) % 9**a
        data.append(row)
        angle = (angle+F(P, V[:1])) % 9**m
    require(angle == 0, "period")
    for i, row in enumerate(data):
        for a in range(1, m+1):
            W = [follow(d, identity(a), w) for w in zip(*row['V', a])]
            offset = principal_log(a, W[0][1])-principal_log(a, W[1][1])
            require((row['T', a]+offset) % 9**a == data[(i+a) % N]['C', a],
                    "transport")
            require(row['T', m] % 9**a == row['T', a], "nested angle")
            inc = F(row['P', a], row['V', 1])
            require((data[(i+1) % N]['C', a]-inc) % 9**a == row['C', a],
                    "recover past angle")

    # Partition weight W(A)=product |cell|^|cell|, so a ratio encodes
    # 2^(N*conditional entropy). No stationarity assumed in the identities.
    def weight(*fields):
        sizes = Counter(tuple(r[f] for f in fields) for r in data)
        return prod(n**n for n in sizes.values())

    def H(a, *g):
        return Rat(weight(*g), weight(a, *g))

    def I(a, b, *g):
        return H(a, *g)/H(a, b, *g)

    V, X = ('V', m), ('X', m)
    A = H(('C', m), ('P', m))
    require(A == H(('T', m), V), "stationarity (7)")
    for L in (1, 2):
        gains = losses = budget = chain = middle = Rat(1)
        for j in range(0, m, L):
            t = j+L
            x, p, c, T = ('X', j), ('P', t), ('C', t), ('T', t)
            for r in data:
                r['B'] = r[p][:L]
                ref = ((1, 1),)*L + r['P', j]
                diff = (r[T]-r['C', j]-F(ref, r['V', t])) % 9**t
                require(diff % 9**j == 0, "centering")
                r['Z'] = diff//9**j
            D = I(('C', j), p, ('P', j))
            G = I(T, p, x, V)
            J = I(('X', t), V, x)
            loss = I(c, V, x, p)
            require(H(c, x, p)*H(('C', j), ('P', j)) == H(c, p)*D,
                    "sign of D")
            require(H(T, x, V) == G*H(c, x, p)/loss, "translation")
            require(H(T, ('T', j), V) >= H(T, x, V), "conditioning")
            require(I('B', 'Z', x, ('V', L)) <= J*G, "centering budget")
            require(1 <= loss <= J and min(D, G) >= 1, "loss bound")
            chain *= H(T, ('T', j), V)
            middle *= H(T, x, V)
            gains *= D*G
            losses *= loss
            budget *= J
        require(chain == A and middle*losses == A*gains, "telescoping")
        require(1 < gains <= losses <= budget == I(X, V), "budget")
    print("Stationary 127-phase ledger: (7)-(9), nonzero gains and leakage")


def rectangles():
    L, R = 5, 2
    W, q = words(L), 9**L
    count = 0
    for d, j in product((1, 5), (0, 1, 3)):
        n = L+j
        M = 9**n
        tables = []
        for s in SIGNS:
            tail = (s,)*j
            outputs = [follow(d, identity(n), b+tail) for b in W]
            table = {}
            for v in W:
                args = (raw(d, M, v), raw(d, M, v+(-s,)*j))
                for x in args:
                    base = correction(outputs[0], x)
                    for b, U in zip(W, outputs):
                        diff = (correction(U, x)-base) % M
                        require(diff % 9**j == 0, "reference low digits")
                        K = diff//9**j
                        require(table.setdefault((b, v), K) == K, "truncate V")
            tables.append(table)

        def cross(lane, r, a, b, v):
            bp = tuple(x if k >= L-r else -x for k, x in enumerate(b))
            vp = tuple(x if k < a else -x for k, x in enumerate(v))
            f = tables[lane]
            return f[b, v]-f[bp, v]-f[b, vp]+f[bp, vp]

        for r, a, i in product(range(R), range(R), range(32)):
            for other_r, other_a in product(range(r, L+1), range(R, L+1)):
                x = cross(0, r, a, W[i], W[31-i])
                y = cross(1, other_r, other_a, W[31-i], W[i])
                step = gcd(q, x-y)
                require(step == 9**(r+1+a) and q//step >= 9**(L-2*R+1),
                        "two-lane rectangle")
                count += 1
        if not j:
            x, y = (cross(i, 0, 0, W[0], W[0]) for i in range(2))
            require((x-y) % q == 0 and x % q, "unprotected lanes can cancel")
    print("Two-lane rectangles:", count, "including j=0 and unequal other tails")


def orbits_and_collisions():
    for l in range(1, 4):
        q = 9**l
        lifts = Counter(g % q for g in range(1, 9*q, 9))
        require(set(lifts.values()) == {9}, "uniform reduction")
        for h in range(q):
            if h % 9:
                visits = Counter((h*g) % q for g in lifts)
                require(max(visits.values()) <= 3 and 27*len(visits) >= q,
                        "shell stabilizer")
    # Zeros in rho: test the supported Jensen comparison by clearing logs.
    weights, scores = [0, 2, 5, 0, 3, 1, 0, 4, 2], list(range(1, 10))
    N = sum(weights)
    lhs = prod((N*y)**x for x, y in zip(weights, scores))
    rhs = sum(y for x, y in zip(weights, scores) if x)**N
    require(lhs <= rhs*prod(x**x for x in weights), "Jensen on support")
    for d, m in product((2, 7), range(1, 6)):
        W = words(m)
        U = follow(d, identity(m), (1, -1, -1))
        rows = []
        for w in W:
            A = follow(d, U, w)
            rows.append([follow(d, A, v)[1] for v in W])
        total = 0
        for i, u in enumerate(W):
            for j, w in enumerate(W):
                hits = [v for v, x, y in zip(W, rows[i], rows[j]) if x == y]
                total += len(hits)
                if i == j:
                    continue
                a = next(b for b in range(m) if u[~b] != w[~b])
                depth = m-a-1
                residues = {raw(d, 9**depth, v) for v in hits}
                require(len(residues) <= 1 and len(hits) <= 2**(a+1),
                        "hidden word collisions")
                if not depth:
                    require(len(hits) in (0, len(W)), "constant last-digit test")
        if m == 2 and d == 2:
            require(rows[0] == [73, 37, 1, 37] and rows[2] == [1, 46, 10, 46]
                    and rows[1] == rows[3], "both last-digit cases")
        require(total <= (m+1)*len(W)**2, "mean square of slopes")
    print("All shell frequencies through l=3; hidden-word bound through m=5 (last digit: none or all)")


def controller():
    for d in (1, 2, 4, 5, 7, 8):
        for s, h, a in product(SIGNS, range(9), SIGNS):
            U = (0, (1+9*d*h) % 81, (9*d*s*41) % 81)
            require(advance(d, U, a) ==
                    (0, (1+9*d*(h+s*a)) % 81, (9*d*a*41) % 81), "jet")
    for k in (9, 10):
        # Constrain even the idle spare to be equal; count actual singleton fills.
        fillers = {2*e+i for e in (0, 1) for i in range(k-3)}
        require(fillers == set(range(k-1)), "parked pair")
        for j in range(9):
            choices = {p for p in range(3) if any((p+a) % 9 == j for a in fillers)}
            if k == 10 or j:
                require(1 in choices and choices.intersection((0, 2)), "start")
            for sign in SIGNS:
                blocked = (1+sign not in choices)
                require(blocked == (k == 9 and j == sign % 9), "blockade")
        for j in range(1, 9):
            require(any(1 <= j-i <= 6 for i in range(k-6)), "outside split")
    graph = {z: set() for z in range(9)}
    for z, tau in product(range(9), SIGNS):
        dest = (z+2*tau) % 9
        if dest:
            for b in range(9):
                require(any((b-o*(z+tau)-tau*o) % 9 for o in SIGNS),
                        "blocked twice")
            graph[z].add(dest)
    for z in graph:
        seen = {z}
        for _ in range(9):
            seen = seen.union(*(graph[v] for v in seen))
        require(seen.issuperset(range(1, 9)), "step-two reachability")
    for b in range(9):
        pair = {(b+2*o) % 9 for o in SIGNS}
        require(pair.intersection(range(2, 8)), "two splits")
        require(pair.intersection(range(1, 7)), "core avoids 7,8,0")
        for z in (1, 3):
            require(any((b+z*o) % 9 for o in SIGNS), "spare exit")
    print("Jet updates, all blockades, bank/spare and seven-lane choices passed")


def tune(d, U, want):
    a = len(U)-1
    size = 9**(a-1)
    n = 3*a+2*size
    prefix, slopes, answer = U, set(), None
    common = shape(follow(d, identity(a), (1,)*a))
    for r in range(a+size):
        if r >= a:
            V = follow(d, prefix, (1,)*(n-2*r))
            require(shape(V) == common, "end window")
            if slopes and a > 1:
                require((V[1]-(1-36*d)*last) % 81 == 0, "generator")
            slopes.add(V[1])
            last = V[1]
            if last == want % (9**a):
                answer = (1, -1)*r+(1,)*(n-2*r)
        prefix = follow(d, prefix, (1, -1))
    require(slopes == set(range(1, 9**a, 9)) and answer is not None, "slope cover")
    return answer


def center_test():
    # Two adjacent events across the 0-to-1 digit boundary at m=2. Start
    # just after the first tuning, realizing its shape by a long plus word.
    d, u, a = 2, 18, 4
    n2 = 1+3*a+2*9**(a-1)
    N = n2+a-2
    p, q = N+2, 9**(N+2)
    base = shape(follow(d, identity(a), (1,)*a))
    lanes = []
    for sign, want in ((1, 1+u**3), (-1, 1)):
        w = (sign,)+tune(d, advance(d, base, sign), want)
        require(len(w) == n2, "event time")
        lanes.append(w)
    # Evaluate Y_(+^p) at actual arguments by direct division with guard.
    S = (1,)*p
    guard = 9**(2*p)
    zero = raw(d, guard, S)
    def centered(x):
        num = raw(d, guard, S, x)-zero
        require(num % q == 0, "guard")
        return num//q % q

    # S^p'(0)/9^p, kept as a unit. No expanded giant jet is needed.
    y, deriv = 0, 1
    for _ in S:
        z = u*y % q
        deriv = deriv*d*(1+z*(1+z*(9+8*z))) % q
        y = raw(d, q, (1,), y)
    inv = pow(deriv, -1, q)
    sums, finals = {}, set()
    for later in (0, 1):
        args, maps = [], []
        for w, s in zip(lanes, ((-1, 1) if later else (1, -1))):
            tail = (s, 1)
            x = raw(d, q, w+tail)
            args.append(centered(x)*inv % q)
            maps.append(follow(d, base, w))
        if later:
            maps.reverse()
        finals.add(tuple(tuple(c % 81 for c in follow(d, U, (s, 1)))
                         for U, s in zip(maps, (1, -1))))
        for first in (0, 1):
            sums[first, later] = (sum(args)+pow(u, N, q)*args[first]) % q
    require(len(finals) == 1, "planned final jets")
    for bit in (0, 1):
        require((sums[1, bit]-sums[0, bit]+2*u**N) % (q//9) == 0,
                "earlier exchange")
        require((sums[bit, 1]-sums[bit, 0]+2*u**(N+1)) % q == 0,
                "later exchange")
    require(len(set(sums.values())) == 4, "independent changes")
    # Even arbitrary higher carries on each digit cannot spoil the next choice.
    reached = {0}
    for j in range(4):
        reached = {(x+2*i*u**j+(x+i*i)*u**(j+1)) % (9**4)
                   for x in reached for i in range(9)}
        require(len({x % 9**(j+1) for x in reached}) == 9**(j+1), "digit cover")
    print("Actual two-event centers: N =", N, "all four schedules; digit model 9^4")


def histograms():
    d, m, q = 2, 3, 729
    incoming = [follow(d, identity(m), w) for w in words(4)[:9]]
    tuned = [follow(d, U, tune(d, U, a))
             for U, a in zip(incoming, [1]*8+[-8])]
    xs = [raw(d, q, w) for w in words(m)]
    require(all(sum(evaluate(U, x) for U in tuned) % q == 0 for x in xs),
            "common arguments")

    def histogram(maps, codes, modulus):
        h = Counter({0: 1})
        for U in maps:
            g = Counter()
            for x in codes:
                a = evaluate(U, x)
                for y, multiplicity in h.items():
                    g[(y+a) % modulus] += multiplicity
            h = g
        return h

    require(histogram(tuned, xs, q)[0] == 2**m, "nine pure subballs")
    require(histogram(tuned[:8], xs, q)[8*evaluate(tuned[0], xs[0]) % q] == 1,
            "eight singleton")
    bank = [follow(d, identity(m), w) for w in [(1, 1, 1), (-1, 1, -1)]]
    core = histogram(bank+incoming[:5], xs, q)
    require(all(y in core for y in range(q) if 1 <= ((7+y)*5) % 9 <= 6),
            "core ball")
    # Four-lane entropy and density power under a one-digit split.
    group = incoming[:4]
    whole = histogram(group, xs, q)
    cells, mixed = Counter(), Counter()
    sums = Counter()
    for col in words(4):
        b = sum(evaluate(U, s) for U, s in zip(group, col))
        child = [advance(d, U, s) for U, s in zip(group, col)]
        tail = histogram(child, [raw(d, 81, w) for w in words(2)], 81)
        cells[b % 9] += 1
        for z, weight in tail.items():
            sums[(b+18*z) % q] += weight
            mixed[b % 9, col, z] = weight
    require(sums == whole, "affine prefix recombination")
    def power(h):
        return prod(n**n for n in h.values())
    require(power(whole) <= power(cells)**256 * power(mixed), "entropy deficit")
    require(sum(v*v for v in whole.values()) <=
            sum(cells[b]*v*v for (b, _, _), v in mixed.items()), "convexity")
    # A finite restriction: test all descendants at their own tail sums.
    # Only full, untrimmed observations set the cutoffs.

    symbols = words(4)
    levels = {(): group}
    for n in (0, 1):
        for pre in product(symbols, repeat=n):
            for col in symbols:
                levels[pre+(col,)] = [advance(d, U, s) for U, s in zip(levels[pre], col)]
    obs = {}
    for path in product(symbols, repeat=m):
        tests = []
        for n in range(m):
            maps = levels[path[:n]]
            for l in range(1, m-n+1):
                y = sum(evaluate(U, raw(d, 9**l, w))
                        for U, w in zip(maps, zip(*path[n:n+l]))) % (9**l)
                tests.append((n, l, path[:n], y))
        obs[path] = tests
    original = Counter(e for tests in obs.values() for e in tests)
    def good(e, weight):
        n, l, _, _ = e
        return weight * 9**(2*l) <= 4*(n+1)*10**l*16**(m-n)
    keep = [row for row in obs.values() if all(good(e, original[e]) for e in row)]
    reduced = Counter(e for row in keep for e in row)
    require(all(good(e, count) for e, count in reduced.items()), "tail bound")
    require(all(good(e, w) or not reduced[e] for e, w in original.items()), "deletion")
    print("Unrenormalized survivors:", len(keep), "of", len(obs))
    require(len(obs)//2 <= len(keep) < len(obs), "restriction size")
    print("Depth 3: core coverage, nine = 8, eight = 1; four-lane split passed")


if __name__ == "__main__":
    boundaries()
    ledger()
    rectangles()
    orbits_and_collisions()
    controller()
    center_test()
    histograms()
    rational_signal()
    print("PASS: finite checks only")
