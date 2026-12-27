# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Exact finite controls for R12-X. No claims about infinite survival."""
from fractions import Fraction as Q
from itertools import product
from math import gcd, isqrt, lcm


def inv(n):
    return Q(1, n*n)


def root(x):
    # Includes the exact-square case, without rounding a real square root.
    return 1 + isqrt((x.denominator-1)//x.numerator)


def ordinary(x, depth):
    ns = []
    for _ in range(depth):
        if x == 0:
            break
        n = root(x)
        assert inv(n) <= x < inv(n-1)
        ns.append(n)
        x -= inv(n)
    return ns, x


def simplest(lo, hi):
    """Closed interval, minimum denominator, least numerator at ties."""
    assert 0 <= lo <= hi
    stack = []
    while True:
        a = lo.numerator // lo.denominator
        if lo == a or a+1 <= hi:
            z = Q(a if lo == a else a+1)
            break
        stack.append(a)
        lo, hi = 1/(hi-a), 1/(lo-a)
    for a in reversed(stack):
        z = a + 1/z
    return z


def check_min():
    ends = sorted({Q(a, b) for b in range(1, 13) for a in range(2*b+1)})
    count = 0
    for i, lo in enumerate(ends):
        for hi in ends[i:]:
            for d in range(1, lo.denominator+1):
                a = -((-lo.numerator*d)//lo.denominator)
                if Q(a, d) <= hi:
                    assert simplest(lo, hi) == Q(a, d)
                    break
            else:
                raise AssertionError("no rational endpoint")
            count += 1
    return count


class Cuts:
    """P[h] before h, W[h] at h, box[i] = I_(i+2), c as in R11-F."""
    def __init__(self, ns, seed=1):
        self.ns = ns
        self.P, self.W = [Q(0)], [seed**2]
        self.box, self.c, self.y = [], [], []
        self.beta, self.m, self.U = [], [], []
        M, upper = seed, Q(1)
        for h, n in enumerate(ns):
            assert n >= 8 and (not h or n > ns[h-1])
            upper = min(upper, self.P[-1]+inv(n-1))
            self.P.append(self.P[-1]+inv(n))
            assert self.P[-1] < upper
            M = lcm(M, n)
            w = M*M
            assert w % self.W[-1] == 0 and w % (n*n) == 0
            self.beta.append(w//(n*n))
            self.m.append(w//self.W[-1])
            self.W.append(w)
            if h >= 1:
                t = self.W[h-1]*(self.P[h+1]-self.P[h-1])
                self.U.append(-(-t.numerator//t.denominator))
            if h >= 2:
                i = h-2
                lo = self.P[h+1]
                self.box.append((lo, upper))
                assert upper-lo <= inv(n-1)-inv(n) < Q(4, n**3)
                assert ns[i]**9 < 4**5*n**4
                w0 = self.W[i]
                z = simplest(w0*lo, w0*upper)
                self.c.append(z.denominator)
                self.y.append(z/w0)
                assert lo <= self.y[-1] <= upper

    def passes(self, i):
        return (self.U[i]+self.beta[i-1]) % self.m[i-1] == 0

    def edge(self, i, j):
        a, b = self.c[i], self.c[j]
        m = self.W[j]//self.W[i]
        lam = lcm(a//gcd(a, m), b)
        assert lam == a*b//gcd(a, m*b)
        lo, hi = self.box[i]
        area = self.W[j]*(hi-lo)
        change = self.y[j] != self.y[i]
        det = self.W[j]*lam*abs(self.y[j]-self.y[i])
        assert det.denominator == 1 and det <= lam*area <= a*b*area
        if change:
            assert det >= 1
        else:
            assert b == a//gcd(a, m)
            for h in range(i, j+1):
                d = (self.y[i]*self.W[h]).denominator
                assert self.c[h] <= d <= a
                left, right = self.box[h]
                if d*d*self.W[h]*(right-left) < 1:
                    assert self.y[h] == self.y[i] and self.c[h] == d
        if j >= i+3:
            assert (self.W[j]*lo).denominator == 1
            assert self.y[j] > lo and b*area >= 1
        return lam, lam*area, a*b*area


def endpoints():
    # The first one dies on the next extension. The second is an upper
    # endpoint even though the three-root word has a nonempty interior.
    a = Cuts([8, 16, 47, 250], 16*47)
    assert a.y[0] == a.P[3] < a.P[4] and a.c[0] == 1
    assert a.edge(0, 1)[1] >= 1
    b = Cuts([8, 16, 481], 480)
    assert b.c[0] == 1 and b.y[0] == b.P[2]+inv(480) == b.box[0][1]
    assert root(b.y[0]-b.P[2]) == 480
    # Real interior point, no equality at either boundary.
    assert ordinary(sum(b.box[0])/2, 3)[0] == b.ns


def adaptive():
    x = Q(1, 50)
    ns, rem = ordinary(x, 10)
    assert rem > 0
    t = Cuts(ns)
    assert t.c == [50, 25, 25, 25, 1, 1, 1, 1]
    path = [0]
    while path[-1] < len(t.c)-1:
        i = path[-1]
        good = [j for j in range(i+1, len(t.c)) if t.edge(i, j)[1] < 1]
        assert good
        path.append(max(good))
    assert path == [0, 2, 4, 5, 6, 7] and all(y == x for y in t.y)
    assert all(lo < x < hi for lo, hi in t.box)
    lam, cost, crude = t.edge(2, 4)
    assert lam == 1 and cost < 1 <= crude
    assert lcm(t.c[2], t.c[4])*cost >= 1
    print("adaptive", path, "costs", t.c, "2->4", cost, crude)


def controls():
    pairs = changes = skip = long_edges = ceilings = identities = 0
    for q in (50, 53, 59, 67, 73, 83, 101, 123, 147, 163, 191, 221, 293, 353, 457, 18432):
        x = Q(1, q)
        ns, rem = ordinary(x, 11)
        if rem == 0:
            ns.pop()  # discard the terminal cell
        if len(ns) < 4:
            continue
        t = Cuts(ns, q)
        extra = []
        for i, n in enumerate(ns):
            R = x-t.P[i]
            assert inv(n) < R < inv(n-1)
            V = t.W[i]*R
            assert V.denominator == 1
            nxt = t.W[i+1]*(R-inv(n))
            assert nxt == t.m[i]*V-t.beta[i] > 0
            z = n*n*R-1
            d, e = z.numerator, z.denominator
            assert 0 < z < Q(4, n) and nxt % d == 0 and t.W[i] % e == 0
            extra.append((d, e))
            if i < len(ns)-1 and t.W[i]*(x-t.P[i+2]) < 1:
                assert t.U[i] == V
                if i:
                    assert t.passes(i)
                    ceilings += 1
        for i in range(1, len(ns)-1):
            d, e = extra[i]
            prev, later = extra[i-1][0], extra[i+1][1]
            ambient = ns[i]**2*e*prev
            assert ns[i]**2*e % later == 0
            assert ns[i]**2*prev % (d+e) == 0
            assert ambient % lcm(e*(e+d), later) == 0
            assert gcd(e*(e+d), later)*ambient >= e*(e+d)*later
            identities += 1
        for seed in ((1, q, 192) if q == 18432 else (1, q)):
            a = Cuts(ns, seed)
            for i in range(len(a.c)):
                for j in range(i+1, len(a.c)):
                    _, cost, _ = a.edge(i, j)
                    pairs += 1
                    long_edges += j >= i+3
                    if j == i+2:
                        # eta=1/2, delta=1/4; exact cutoff test
                        N = ns[j]
                        if (a.W[j]**2 <= N**5 and a.c[i]**4 <= ns[i]
                                and a.c[j]**4 <= N and N**5 >= 4**41):
                            assert cost < 1 and a.y[i] == a.y[j]
                            skip += 1
        # One deliberately changed legal finite prefix, not a new seed claim.
        altered = Cuts(ns[:-1]+[ns[-1]+1], 1)
        for i in range(len(altered.c)-1):
            altered.edge(i, i+1)
            changes += altered.y[i] != altered.y[i+1]
    assert min(pairs, changes, skip, long_edges, ceilings, identities) > 0
    print("edges/changes/cutoff/long/ceilings/divisibilities",
          pairs, changes, skip, long_edges, ceilings, identities)


def finite_carries():
    runs = failures = failures_after_plateau = 0
    for q in (50, 101, 147, 191, 18432):
        ns, rem = ordinary(Q(1, q), 10)
        assert rem > 0
        for seed in (1, q, 192):
            for jump in (0, 1, 7):
                a = Cuts(ns[:-1]+[ns[-1]+jump], seed)
                for i in range(len(ns)-4):
                    if a.W[i]*(inv(ns[i+2]-1)+inv(ns[i+2])) >= 1:
                        continue
                    h = a.U[i+1]-a.m[i]*a.U[i]+a.beta[i]
                    if all(a.passes(k) for k in (i+1, i+2, i+3)):
                        assert h == 0
                        runs += 1
                    elif h:
                        failures += 1
                        failures_after_plateau += a.m[i] == 1
    p = Cuts([8, 24, 125, 1500, 60000], 24)
    assert p.m[0] == p.m[1] == 1 and p.passes(1) and p.passes(2)
    assert p.W[0]*(inv(124)+inv(125)) < 1
    assert p.U[1]-p.U[0]+p.beta[0] == 1 and not p.passes(3)
    failures += 1
    failures_after_plateau += 1
    assert runs and failures
    print("three-check runs/nonzero defects/plateau defects", runs, failures,
          failures_after_plateau)


def pell():
    # Exact V=2 proposal, including its actual successor after a parity failure.
    x = Q(2, 192**2)
    ns, rem = ordinary(x, 8)
    assert rem > 0
    t = Cuts(ns, 192)
    lifts = [t.W[i]*(x-t.P[i]) for i in range(len(ns))]
    assert lifts[:6] == [2]*6 and lifts[6] == 3145168096063177073439746
    b, s, g = 12, 17, 8
    for i in range(4):
        assert s*s-2*b*b == 1 and t.W[i] == (2*b*g)**2 and ns[i] == g*s
        assert t.m[i] == s*s
        b, s = 2*b*s, 2*s*s-1
        if g == 1:
            assert s % 2 == 1 and ns[i+1] == (s+1)//2
            break
        g //= 2
    assert all(t.passes(i) for i in range(1, 7))
    # One can make the doubling prefix arbitrarily long by changing entry.
    for length in range(1, 10):
        b, s = 2, 3
        while s <= 2**length:
            b, s = 2*b*s, 2*s*s-1
        g = 2**length
        M = 2*b*g
        R = Q(2, M*M)
        for _ in range(length+1):
            assert s*s-2*b*b == 1 and M == 2*b*g
            n = root(R)
            assert n == g*s
            M = lcm(M, n)
            R -= inv(n)
            assert M*M*R == 2
            b, s = 2*s*b, 2*s*s-1
            g //= 2
    print("Pell lift prefix", [int(v) for v in lifts[:7]])


def sparse_breaks():
    # One prefix of the infinite real construction. Only root selection
    # changes at a separator. D, the initial root and the LCM rule do not.
    ns, hs, Ms, ss = [], [], [], []
    b, s, h = 12, 17, 3
    for i in range(13):
        assert s*s-2*b*b == 1 and b % 2**(i+3) == 2**(i+2)
        hs.append(h)
        Ms.append(2*b*2**h)
        ss.append(s)
        if h:
            n = 2**h*s
            h -= 1
        else:
            n = 2**(2*i+5)*s
            h = i+1
        if ns:
            assert n*n >= ns[-1]**3
        ns.append(n)
        b, s = 2*b*s, 2*s*s-1
    t = Cuts(ns, 192)
    assert all(t.W[i] == M*M for i, M in enumerate(Ms))
    for i, h in enumerate(hs[:-1]):
        if h:
            assert 2*t.m[i]-t.beta[i] == 2
            assert inv(ns[i]) < Q(2, t.W[i]) < inv(ns[i]-1)
    breaks = [i for i, h in enumerate(hs) if h == 0]
    assert breaks == [3, 8]
    for j in breaks:
        i = j-1
        assert t.c[i]*2 > ss[i]**2 and t.c[i]*8 > ns[i]**2
        i = j-2
        w = t.W[i]
        dist = Q(2, (ss[i]*ss[i+1])**2) - Q(w, ns[j]**2)
        length = w*(t.box[i][1]-t.box[i][0])
        assert dist > 0 and t.c[i]*2 > (ss[i]*ss[i+1])**2
        lower = -(-dist.denominator//dist.numerator)
        if j == 3:  # the eventual width argument is not yet valid
            assert length < dist**2 and t.c[i] > lower
        else:
            assert length > dist**2 and t.c[i] == lower
        for a in (j-1, j):
            candidate = t.P[j+1]+Q(2, t.W[j+1])
            assert t.box[a][0] < candidate < t.box[a][1]
            assert t.c[a] <= t.W[j+1]//t.W[a]
    cheap = [i for i in range(len(t.c)) if hs[i] >= 3]
    for i in cheap:
        assert t.c[i] == 1 and t.y[i] == t.P[i]+Q(2, t.W[i])
        assert t.box[i][0] < t.y[i] < t.box[i][1]
        for j in cheap:
            if i < j <= i+2:
                assert t.edge(i, j)[1] < 1
    print("separators", breaks, "certified unit-cost cuts", cheap)


def triple():
    checks = 0
    for r in range(2, 10):
        for B in range(9*r+1, 15*r):
            if gcd(B, r) != 1:
                continue
            ns, tail = ordinary(Q(r*r, B*B), 3)
            if len(ns) < 3 or not tail:
                continue
            n, m, l = ns
            a = gcd(n, m)
            b = gcd(n//a, l)
            c = gcd(m//a, l//b)
            x, y, z = n//(a*b), m//(a*c), l//(b*c)
            Z = tail*(B*a*b*c*x*y*z)**2
            assert Z.denominator == 1
            k, H = r*n-B, r*n+B
            assert 0 < k < r
            assert Z == k*H*(c*y*z)**2 - (B*x)**2*((b*z)**2+(a*y)**2)
            obstruction = 16*r*r*a*a*Z + k*k*((z*k)**2+4*r*r*x*x*a**4*y*y)
            assert obstruction >= H and obstruction % H == 0
            checks += 1
    assert checks > 0
    return checks


def rates_and_margins():
    # At 2 after dividing out the forced common powers; Q is an odd unit.
    count = 0
    for rate in (3, 7):
        for Qodd in range(1, 8, 2):
            for a in range(1, 8, 2):
                for b in range(1, 8, 2):
                    for c in range(1, 8, 2):
                        coeff = ((a*b*c)**2-rate)//2
                        unit = Qodd*(a*a+b*b+c*c)*pow(coeff, -1, 4) % 4
                        assert unit == (Qodd if rate == 3 else -Qodd) % 4
                        assert rate*unit % 4 != unit
                        count += 1
    assert all(sum(v) % 5 for v in product((1, 4), repeat=3))
    assert all(len(set(v)) == 3 for v in product((1, 2, 4), repeat=3) if sum(v) % 7 == 0)
    N, tau = 128, Q(1, 10**10)
    r = (N+1)**2-1
    assert (Q(1, 2)-41*tau)/2 > Q(1, 5)
    assert 16*N+(2*r+1)*N*6*tau-r*Q(1, 5) < -1
    assert 3*(r+1)*N*6*tau < Q(1, 10)
    return count


if __name__ == "__main__":
    print("minimum intervals", check_min())
    endpoints()
    adaptive()
    controls()
    finite_carries()
    pell()
    sparse_breaks()
    print("triple congruences", triple(), "odd-rate controls", rates_and_margins())
    print("[EXACT COMPUTATION] R12-X PASS")
