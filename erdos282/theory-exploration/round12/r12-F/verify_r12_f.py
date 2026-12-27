# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Finite controls for R12-F. No external programs, data files or floating point."""
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt, lcm, prod

if not __debug__:
    raise RuntimeError("assertions required")

O = (8, 11, 16, 13, 16, 11, 8, 13)
DISKS = {0: (4, 11), 4: (6, 9)}


def row(i):
    return O[i % 8], O[(i + 1) % 8]


def odd_tables():
    for p, start, simple, extra in [(13, 0, (4, 11), ()), (13, 4, (6, 9), ()),
                                    (11, 2, (4, 5), ()), (11, 6, (1, 3, 6, 8), (10,))]:
        lists = [[], []]
        for b in range(1, p):
            x, good = b, True
            for i in range(start, start + 4):
                a, r = row(i)
                good &= (2*x+r) % p != 0
                if a == p:
                    if x and (x+r) % p == 0:
                        lists[not good].append(b)
                else:
                    x = x*(x+r)*pow(a, -1, p) % p
        assert lists == [list(simple), list(extra)]
    for i in (1, 3, 5, 7):
        a, R = row(i)
        c = row(i+1)[1]
        hits = [x for x in range(1, R, 2) if (x*(x+R)-a*(R-c)) % (2*R) == 0]
        assert hits == ([1, 7] if R == 8 else [7, 9])


def inverse(target, modulus, disk, forward, p):
    """disk=(residue,step); forward(x,m) is computed modulo m."""
    x, step = disk
    m = 2 if p == 2 else 1
    if m == 2:
        assert forward(x, m) == target % m
    while m < modulus:
        m *= p
        roots = [x+k*step for k in range(p) if forward(x+k*step, m) == target % m]
        assert len(roots) == 1
        x, step = roots[0], step*p
    return x, step


def odd_inv(y, m, p, start, length, symbol):
    def forward(x, mod):
        for i in range(start, start+length):
            a, r = row(i)
            if a == p:
                assert i == start+length-1 and (x+r) % p == 0
                return x*((x+r)//p) % mod
            x = x*(x+r)*pow(a, -1, mod*p) % (mod*p)
        raise AssertionError
    return inverse(y, m, (symbol, p), forward, p)


def pair_inv(y, m, i):
    a, R = row(i)
    c = row(i+1)[1]

    def forward(x, mod):
        v = x*(x+R)*pow(a, -1, R*mod) % (R*mod)
        assert (v+c) % R == 0
        return v*((v+c)//R) % mod
    return inverse(y, m, (1 if R == 8 else 7, R), forward, 2)


def fixed_guards(N):
    x, m, y, h = 1, 2, 0, 1
    ans = {}
    for n in range(1, N+1):
        for i in (7, 5, 3, 1):
            x, m = pair_inv(x, m, i)
        # 8z=x0(x0+11) on the initial guard 13 mod 16
        z, t = inverse(x, m, (13, 16), lambda b, u: (b*(b+11)//8) % u, 2)
        y, h = odd_inv(y, h, 11, 6, 4, 3)
        y, h = odd_inv(y, h, 11, 2, 4, 4)
        w, v = odd_inv(y, h, 11, 0, 2, 9)
        assert t == 2**(4+10*n) and v == 11**(1+2*n)
        if n > 1:
            assert (z-ans[n-1][0]) % (t//1024) == 0
            assert w % 11**(2*n-1) == ans[n-1][0] % 11**(2*n-1)
        ans[n] = (z+t*((w-z)*pow(t, -1, v) % v), t*v)
    return ans


def norm(v):
    return sum(x*x for x in v)


def shortest(x, M):
    a, b = (M, 0), (x, 1)
    while True:
        if norm(a) > norm(b):
            a, b = b, a
        k = round(F(sum(u*v for u, v in zip(a, b)), norm(a)))
        if not k:
            break
        b = tuple(v-k*u for u, v in zip(a, b))
    assert abs(a[0]*b[1]-a[1]*b[0]) == M
    assert (a[0]-x*a[1]) % M == 0
    return a


def threats(x, M):
    z = x if 2*x <= M else x-M
    yield z, 1
    a, b = shortest(x, M)
    if b and gcd(a, b) == 1 and 4*norm((a, b)) <= M:
        yield a, b


def replay(b, rows):
    for i in range(rows):
        a, r = row(i)
        n = (b+a-1)//a
        n += 1-n % 2
        assert b > 3*a and gcd(b, a) == 1 and b % 2
        assert a*n-b == r and gcd(r, b*n) == 1
        b *= n
    return b


def odd_game(N=20):
    guards = fixed_guards(N)
    alive, bits, created = [], [], 0
    high = F(0)
    for t in range(1, N+1):
        trials = []
        for bit in (0, 1):
            stream = bits+[(t.bit_count() % 2, bit)]
            x, M, windows = 0, 1, {}
            for s in reversed(range(t)):
                u, v = stream[s]
                x, M = odd_inv(x, M, 13, 4, 4, DISKS[4][v])
                x, M = odd_inv(x, M, 13, 0, 4, DISKS[0][u])
                assert M == 169**(t-s)
                z, h = guards[t-s]
                windows[s] = ((x, M), (z+h*((x-z)*pow(h, -1, M) % M), h*M))
            keep = []
            for entry in alive:
                s, kind, a, b, weight, born = entry
                z, h = windows[s][kind]
                if (a-b*z) % h == 0:
                    keep.append(entry)
            trials.append((sum((e[4] for e in keep), F()), keep, windows))
        assert trials[0][2][t-1][0][0] != trials[1][2][t-1][0][0]
        assert trials[0][0]+trials[1][0] <= sum(e[4] for e in alive)
        v = int(trials[1][0] < trials[0][0])
        bits.append((t.bit_count() % 2, v))
        _, keep, windows = trials[v]
        alive = [(s, k, a, b, w*F(3, 2), j) for s, k, a, b, w, j in keep]
        for s in range(t):
            for kind, (x, M) in enumerate(windows[s]):
                w = F(1, 128*min(s+1, t-s)**2)
                for a, b in threats(x, M):
                    alive.append((s, kind, a, b, w, t))
                    created += 1
                if t == 1 and kind == 1:
                    b0 = x if x > 24 else x+M
                    b8 = replay(b0, 8)
        mass = sum(e[4] for e in alive)
        high = max(high, mass)
        assert mass < 1
        for s, k, a, b, w, j in alive:
            assert F(3, 2)**(t-j) < 128*min(s+1, j-s)**2
        if t >= 13:
            for x, M in windows[0]:
                base = 169 if M == 169**t else 169*121*1024
                assert 2*min(x, M-x) >= M//base**12
                if base == 169:
                    assert 9*norm(shortest(x, M)) >= M//base**12
    print("O: laps, arrivals, peak<1, b0, bits(b8):", N, created, high < 1, b0, b8.bit_length())
    print("O: control bits", ''.join(str(v) for _, v in bits))


def delta(n):
    return F(1, (n-1)**2)-F(1, n*n)


def cells(ns):
    P, upper = F(0), F(1)
    out = []
    for n in ns:
        upper = min(upper, P+F(1, (n-1)**2))
        P += F(1, n*n)
        assert P < upper
        out.append((P, upper))
    return out


def simplest(lo, hi):
    stack = []
    while -(-lo//1) > hi:
        a = lo//1
        stack.append(a)
        lo, hi = 1/(hi-a), 1/(lo-a)
    z = F(-(-lo//1))
    for a in reversed(stack):
        z = a+1/z
    return z


def sqrt_floor(q):
    return isqrt(q.numerator//q.denominator)


def ceilroot(q):
    return sqrt_floor(q) + (sqrt_floor(q)**2 < q)


def controls():
    for repair in (0, 1):
        ns, W, U = [], [101], 1
        for _ in range(11):
            n = ceilroot(F(W[-1], U))
            assert n >= 8 and U*(n-1)**2 < W[-1] < U*n*n
            ns.append(n)
            U = U*n*n-W[-1]+repair
            W.append(W[-1]*n*n)
        I = cells(ns)
        if not repair:
            assert all(lo < F(1, 101) < hi for lo, hi in I)
        heights = [simplest(lo, hi).denominator for lo, hi in I]
        assert heights == sorted(heights)
        leaders, changes = [], 0
        for i, (lo, hi) in enumerate(I[2:]):
            z = simplest(W[i]*lo, W[i]*hi)
            y, c = z/W[i], z.denominator
            assert lo <= y <= hi
            if repair:
                assert 2*c >= ns[i]**2
            else:
                assert c == 1 and y == F(1, 101)
            if leaders and y != leaders[-1][0]:
                changes += 1
                d = leaders[-1][1]
                L = lcm(d//gcd(d, W[i]//W[i-1]), c)
                assert L*W[i]*(I[i+1][1]-I[i+1][0]) >= 1
            leaders.append((y, c))
        assert changes == 8*repair
        print("X: repair, changes, final entry/residual bits:", repair, changes,
              heights[-1].bit_length(), leaders[-1][1].bit_length())


def local_graph():
    edges = {}
    for m in (2, 3):
        E = set()
        for a, b, c in product(range(1, 5), repeat=3):
            A = (a*b*c)**2 % 5
            S = (a*a+b*b+c*c) % 5
            assert S and A != m
            x = S*pow(A-m, -1, 5) % 5
            E.add((x, m*x*pow(A, -1, 5) % 5))
        assert E == {(1, 2), (1, 3), (2, 4), (3, 4)}
        edges[m] = E
    # General 5-unit triples, independent of factorization.
    for ratio in (2, 3):
        for sign in (1, -1):
            observed = set()
            for roots in product(range(1, 5), repeat=3):
                if pow(prod(roots), -2, 5) != sign % 5:
                    continue
                debit = sum(pow(n, -2, 5) for n in roots)
                x = debit*pow(1-ratio, -1, 5) % 5
                observed.add((x, ratio*x % 5))
            want = {(sign*x % 5, sign*y % 5) for x, y in edges[2] if y == ratio*x % 5}
            assert observed == want
    # Two edges are possible, and opposite orientations permit a cycle.
    E = edges[2]
    assert {(1, 2), (2, 4)} <= E
    assert (4, 3) in {(-a % 5, -b % 5) for a, b in E} and (3, 1) in {
        (-a % 5, -b % 5) for a, b in E}
    for rates in product((2, 3), repeat=3):
        states = set(range(5))
        for i, m in enumerate(rates):
            states = {v for u, v in edges[m] if u in states}
            assert bool(states) == (i < 2)
    print("X: mod 5, both rates:", sorted(edges[2]), "all 8 three-edge schedules blocked")


def traps():
    # Rational design factors; choose fresh, pairwise coprime factors just above target.
    D = 2**160
    T, old, ns, data = F(D), 5*D, [], []
    for m in (3, 7, 3):
        u, v = (F(3, 2), F(7, 5)) if m == 3 else (F(19, 10), F(19, 10))
        w = m/(u*v)
        B = F(sqrt_floor(T**3/u))
        C = F(sqrt_floor(B**3/v))
        abc = []
        for q in (T*B/C, T*C/B, B*C/T):
            x = sqrt_floor(q)+1
            while gcd(x, old) != 1:
                x += 1
            abc.append(x)
            old *= x
        a, b, c = abc
        ns.extend([a*b, a*c, b*c])
        data.append(((a*b*c)**2, a*a+b*b+c*c, m))
        T = F(sqrt_floor(C**3/w))
    ns.append(int(T))
    I = cells(ns)
    assert all(F(1, (b-1)**2) < delta(a) for a, b in zip(ns, ns[1:]))
    W, errors = D*D, []
    for j, (A, S, m) in zip((0, 3, 6), data):
        assert W == lcm(D, *ns[:j])**2
        assert sum(F(A, n*n) for n in ns[j:j+3]) == S
        p, q = ns[j], ns[j+3]
        e = W*(abs(F(A, q*q)-F(m, p*p))+A*delta(q)+m*delta(p))
        assert 0 < e < 1
        errors.append(e)
        W *= A
    # Each exact integer mismatch must cost at least one unit.
    price = -(-1//max(errors))
    assert price > 1
    lo, hi = I[-1]
    # Exact rational in the common cell, not an infinite rational continuation.
    z = (lo+hi)/2
    residual = (D*D*z).denominator
    assert residual >= price
    charges, W = [], D*D
    for j, (A, S, m) in zip((0, 3, 6), data):
        r = z - sum(F(1, n*n) for n in ns[:j])
        h = residual*W*((A-m)*r-S)
        assert h.denominator == 1 and abs(h) <= residual*errors[j//3]
        charges.append(h)
        W *= A
    assert any(charges)
    assert all(lo < z < hi for lo, hi in I)
    print("X: 10-root trap, root bits, guaranteed residual price:", ns[0].bit_length(),
          ns[-1].bit_length(), price)


def x4():
    shifts = [0, 36, 72]
    sets = [{(h+9*t*t) % 27 for t in range(27)} for h in shifts]
    assert not set.intersection(*sets)
    M = 3**8
    sq = {x*x % M for x in range(M)}
    for i, u in enumerate(shifts):
        for v in shifts[i+1:]:
            d = (v-u)//9
            x = 9*(d+1)**2*pow(4, -1, M) % M
            assert all(t % M in sq for t in (x, x+1, x+u-v, x+u-v+1))
    for j in range(6):
        for post, debit in ((1-9*36*j, 9), (9-81*j, 1)):
            assert post % M in sq and (post+debit) % M in sq
    print("X4: integral triple fails; pairs, scaled 1/9 and gaps 81 pass finite controls")


if __name__ == "__main__":
    odd_tables()
    odd_game()
    local_graph()
    traps()
    controls()
    x4()
    print("[EXACT COMPUTATION] R12-F PASS")
