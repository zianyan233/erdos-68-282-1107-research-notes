# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""[EXACT COMPUTATION] Finite controls only. Run with python3 -B."""
from fractions import Fraction as F
from math import gcd, isqrt, lcm, prod

assert __debug__
TAG = "[EXACT COMPUTATION]"


def root(x):
    a, b = x.numerator, x.denominator
    return 1 + isqrt((b - 1) // a)


def floor_root(x, k):
    v = x.numerator // x.denominator
    lo, hi = 0, 1 << ((v.bit_length() + k - 1) // k)
    while hi - lo > 1:
        m = (lo + hi) // 2
        if m**k <= v:
            lo = m
        else:
            hi = m
    assert lo**k <= x < (lo + 1)**k
    return lo


def fac(n):
    out = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        out[n] = 1
    return out


def parts(n):
    f = prod(p**(v//2) for p, v in fac(n).items())
    return f, n//(f*f)


def near(x):
    return (2*x.numerator + x.denominator)//(2*x.denominator)


def exposure():
    counts = [0, 0, 0]
    for den in range(17, 251):
        for a in range(1, (den-1)//16 + 1):
            if gcd(a, den) > 1:
                continue
            r = F(a, den)
            hist = [den]
            old = None
            for _ in range(6):
                if not r:
                    break
                n = root(r)
                P, M = prod(hist), lcm(*hist)
                E = 1
                for j in range(1, len(hist)):
                    h = hist[j]
                    other = lcm(*(hist[:j]+hist[j+1:]))
                    layer = h//gcd(h, other)
                    E *= layer
                    assert gcd(E//layer, layer) == 1
                    assert (M*M*r).denominator == 1
                    assert (M*M*r + (M//h)**2) % (layer*layer) == 0
                B, A = r.denominator, r.numerator
                assert M*M % B == B % (E*E) == 0
                assert P*den*E >= M*M
                if old:
                    assert E*old[0] >= M
                    assert old[1]*E*E*old[2]*den >= M*M
                if B.bit_length() <= 29:
                    f, T = parts(B)
                    C = parts(A)[1]*T
                    assert B*T <= M*M and A*T <= r*P*den*E
                    assert gcd(C, E) == 1
                    for p in fac(E):
                        if p > 2:
                            assert pow(-C, (p-1)//2, p) == 1
                        else:
                            assert -C % min(8, (E*E) & -(E*E)) == 1
                    counts[2] += 1
                counts[0] += 1
                counts[1] += int(E > 1)
                old = M, E, P
                r -= F(1, n*n)
                hist.append(n)
    assert min(counts) > 100
    print(TAG, "A cuts / exposed / class checks:", *counts)


def slips():
    # The rounded three-root values are tested on exact, finite prefixes.
    for mode in (0, 1):
        P, A = (101, 1) if mode else (103, 1)
        ns, rows = [], []
        for j in range(11):
            n = root(F(A, P))
            ns.append(n)
            rows.append((A, P))
            A, P = A*n*n - P + mode, P*n*n
            assert 0 < A and P > 0
        for i, (a, b) in enumerate(rows[:-3]):
            n = ns[i]
            approx = b*sum(F(1, h*h) for h in ns[i:i+3])
            assert near(approx) == a
            assert rows[i+1][0] - a*n*n + b == mode
            err = abs(n*n*(approx-a) - mode)
            assert err <= F(2, ns[i+1]**2) + F(n*n*b, (ns[i+3]-1)**2)
            if i >= 4:
                assert err < F(1, 2**16)
            if i >= 5:
                assert err < F(1, 10**5)
        if mode:
            assert all(n >= 5 for n in ns)
            # Backwards finite sum with final incoming state, no decimal tests.
            q = F(A, P)
            for i in reversed(range(len(ns))):
                q += F(1, ns[i]**2)
                assert root(q) == ns[i]
    print(TAG, "A three-root decoders: 8 exact cuts per mode")


def coefficients():
    # Entries: log n, S, lambda, lambda_next. Ignore higher order terms.
    def add(*rows):
        return tuple(map(sum, zip(*rows)))

    def mult(c, row):
        return tuple(c*v for v in row)

    n, S, u, v = [tuple(F(i == j) for i in range(4)) for j in range(4)]
    m = add(mult(F(5, 3), n), u)
    a = add(mult(F(1, 2), n), mult(F(3, 2), S))
    e = add(mult(-F(1, 3), n), mult(-2, u))
    ep = add(mult(-F(1, 3), m), mult(-2, v))
    j = add(mult(2, a), mult(3, e))
    g = add(mult(4, a), e, mult(3, ep))
    assert j == (0, 3, -6, 0) and g == (0, 6, -3, -6)
    excess = F(4**2, j[1])
    assert excess == F(16, 3)
    assert g[1]+g[3] == 0 and (g[1]+g[2])*excess-F(3, 8) > 0
    slope = 2*g[1]+g[2]
    assert slope == 9 and 1/(slope*1024) == F(1, 9216)
    print(TAG, "B vectors:", tuple(map(int, j)), tuple(map(int, g)),
          "slope", slope, "minimum", 1/(slope*1024))


def log_approx(x):
    # log(1+h) lies between successive alternating sums, 0 <= h < 1.
    h = x - 1
    assert 0 <= h < 1
    s = sum((-1)**(d+1)*h**d/d for d in range(1, 8))
    return s, h**8/8


def budgets(b, n, m, z, x, k):
    # Proxy tolerances on point estimates, not propagated interval bounds.
    vals = [F(b*b, 16*n**3), F(m**3, n**5), F(z**3, m**5),
            F(k**3, 1024*x)]
    logs = list(map(log_approx, vals))
    S, lam, nxt, g = (v[0]/d for v, d in zip(logs, [3, 3, 3, 1]))
    d = floor_root(n**4, 9)
    delta = F(1, d)
    assert sum(q for _, q in logs)*10000 < delta and d > 10000
    # Tolerance is only for finite checks, not a proof of a limit.
    assert abs((2*lam-S)/delta-F(16, 3)) < F(1, 100)
    assert abs((6*S-3*lam-6*nxt-g)/delta-F(3, 8)) < F(1, 100)
    assert S > lam+nxt and 0 < nxt < lam/100
    assert abs(9216*x*lam-1) < F(1, 100)
    assert k**3-1024*x == 1


def local_pair(c):
    k = c**3
    x = (k**3-1)//1024
    a = (k*k+x**6)//2
    assert x % 2 == a % 2 == 1 and gcd(x*k, a) == 1
    # y = -c mod x, 4-c mod 8, -x^4/k mod a.
    y = 4*x-c
    y += 8*x*(((-x**4*pow(k, -1, a)-y)*pow(8*x, -1, a)) % a)
    w = F(1, 1024*x)
    sigma = (F(2, 9)+F(1, c**3))*w
    # Finite variant: floor the linearized target. At c=3073 nearest y is one CRT step higher.
    target = F(x**9, 8)*(1-F(3, 2)*sigma)
    y += 8*a*x*((target-y)//(8*a*x))
    assert (y**2+x*x) % (2*a) == (y**3+k) % (4*a*x) == 0
    b, n, m = (y*y-x*x)//2, (y*y+x*x)//(2*a), (y**3+k)//(4*a*x)
    r = F(a*a, b*b)
    assert gcd(a, b) == gcd(b, n) == gcd(x*y, b*n) == 1
    assert n % 8 == 5 and m % 2 == 1 and root(r) == n
    r -= F(1, n*n)
    assert r == F((x*y)**2, (b*n)**2) and root(r) == m
    r -= F(1, m*m)
    z = root(r)
    assert r > F(1, z*z)
    assert 2*a == k*k+x**6 and a*n-b == x*x and a*n+b == y*y
    budgets(b, n, m, z, x, k)
    return b, n, m, z, x, k


def split_near(T, residue, avoid):
    u = isqrt(T-1)
    u -= (u-residue) % 4
    while gcd(u*u+1, avoid) > 1:
        u += 4
    return u*u+1


def two_root_bridge(b, p, s):
    goal = floor_root(F(p**7*b**2, 16), 6)
    values = []
    for _ in range(s+1):
        q = split_near(goal, 0, b*p)
        assert p**5 < q**3 and 16*q**3 < (b*p)**2
        values.append(F(b*b, p*p)+F(b*b, q*q))
        goal = (isqrt(q-1)+4)**2+1
    assert s*(max(values)-min(values)) < F(1, 2)
    assert all((x-y)**2*p**3 > 4 for x, y in zip(values, values[1:]))
    survivors = set(range(len(values)))
    for d in range(1, s+1):
        bad = {i for i, t in enumerate(values)
               if (d*t-near(d*t))**2*p**3 <= 1}
        assert len(bad) <= 1
        survivors -= bad
    assert survivors


def joined():
    for c in [1025, 3073, 5121]:
        b, n, m, z, x, k = local_pair(c)
        # One bridge then a matched marker. The old radical divides u^2+1.
        # Alternative entry from b*, not the prescribed T0 = 1/10.
        b0 = 4**((3*b.bit_length()+9)//10+1)
        u = floor_root(F(b, b0), 4)
        u -= u % 2
        d = u*u+1
        j = d*d
        assert j**3 < (b0//4)**2
        B = b0*j
        t = isqrt(n-1)
        t -= (t-2) % 4
        t += 4*((1-t)*pow(4, -1, d) % d)
        N = t*t+1
        assert N % d == 2 and gcd(N, B) == 1
        assert N % 8 == 5 and j % 8 == 1 and N**3 >= j**5
        D = F(1, floor_root(N**4, 9))
        q = F(B**2, 16*N**3)
        M0 = floor_root(N**10*q*(1+16*D), 6)
        M = split_near(M0, 2, B*N)
        Z0 = floor_root(M**10*q**2*F(N**5, M**3)*F(1024*x, k**3)
                        *(1-F(3, 8)*D), 6)
        Z = split_near(Z0, 0, B*N*M)
        budgets(B, N, M, Z, x, k)
        assert B > 0 and not (B == b or N == n)
        assert all(abs(F(i, h)-1)**15*n**2 < 1 for i, h in
                   [(B, b), (N, n), (M, m), (Z, z)])
        assert (B*N*M)**2 > 16*Z**3
        two_root_bridge(B*N*M, Z, 7)
    print(TAG, "B finite proxies: linearized CRT floor (c=3073 non-nearest), alternative entry from b*, point-estimate tolerances")
    print(TAG, "B true local pairs / distinct matched integer blocks: 3 / 3")
    print(TAG, "B bridge controls: 8 choices against 7 multipliers per block")


def chi(a, p):
    s = pow(a, (p-1)//2, p)
    assert s == 1 or s == p-1
    return 1 if s == 1 else -1


def lift(a, p, e):
    # Keep all roots, so either sign at 2 is available.
    R, q = [0], 1
    for _ in range(e):
        R = [u for v in R for u in range(v, v+p*q, q) if (u*u-a) % (q*p) == 0]
        q *= p
    return R


def characters():
    # Small split primes, only testing the historical projection here.
    starts = (1, 5, 10)
    ns, bs, As = [], [256], [19**2]
    for j in range(starts[-1]+2):
        want = 5 if j in starts or j-1 in starts else 1
        for n in range((ns[-1] if ns else 1)+1, 2000000):
            if n % 8 == want and all(n % d for d in range(3, isqrt(n)+1, 2)):
                if j not in starts or all(chi(n, p) == chi(2*(bs[-1]//p), p)
                                          for p in ns):
                    break
        else:
            raise AssertionError("no projected prime")
        ns.append(n)
        As.append(As[-1]*n*n-bs[-1]**2)
        bs.append(bs[-1]*n)
        assert As[-1] > 0 and gcd(As[-1], bs[-1]) == 1
    tests = 0
    assert root(F(As[0], bs[0]**2)) < ns[0]
    for t in starts:
        assert chi(bs[t], ns[t]) == 1
        for p in [2]+ns[:t]:
            e = 10 if p == 2 else 2
            assert any(lift(a*ns[t]-bs[t], p, e) and lift(a*ns[t]+bs[t], p, e)
                       for a in lift(As[t], p, e))
        for i in starts:
            if i >= t:
                continue
            U, V = prod(ns[i:t]), prod(ns[i+1:t+1])
            assert bs[t] == bs[i]*U
            assert prod(chi(bs[i], p) for p in ns[i+1:t+1]) == \
                prod(chi(2, p) for p in ns[i:t])
            assert As[t] == As[i]*U**2 - sum((bs[t]//p)**2 for p in ns[i:t])
            for p in ns[:i]:
                assert chi(V, p) == 1 and lift(V, p, 2)
                assert (As[t]-As[i]*U**2) % (p*p) == 0
                tests += 1
    print(TAG, "B separate historical CRT control:", ns, "old tests", tests)


def weight():
    # M(c) is the least square clearer. Never treat the unreduced numerator
    # as a unit at all primes in the clearer.
    tests = 0
    for l in range(4, 80):
        for N in range(l+1, 121):
            d = gcd(l, N)
            a, b = l//d, N//d
            c = gcd(a*a+b*b, d*d)
            M = c//parts(c)[0]
            D = (a*b*d)**2//c
            pair = F(1, l*l)+F(1, N*N)
            f = parts(D)[0]
            assert pair.denominator == D and f*M == a*b*d and d % M == 0
            for shift in (F(0), F(1, 45), F(17, 392)):
                g = f
                while gcd(g, shift.denominator) > 1:
                    g //= gcd(g, shift.denominator)
                assert (pair+shift).denominator % (g*g) == 0
                tests += 1
    # Genuine finite terminals, using the unused-root rule.
    terms = 0
    for a in range(8, 25):
        for b in range(a+1, 160):
            val = F(1, a*a) + F(1, b*b)
            if root(val) == a:
                assert root(val-F(1, a*a)) == b
                terms += 1
    assert terms > 0
    print(TAG, "C shifted denominator tests / greedy terminal controls:", tests, terms)


if __name__ == "__main__":
    exposure()
    slips()
    coefficients()
    joined()
    characters()
    weight()
    print(TAG, "R10-X PASS")
