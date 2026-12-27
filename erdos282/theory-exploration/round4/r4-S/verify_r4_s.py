# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""[EXACT COMPUTATION] Finite tests only. No inputs or file output."""
from fractions import Fraction as F
from math import gcd, isqrt, lcm, prod
from collections import Counter
from functools import lru_cache

if not __debug__:
    raise SystemExit("assertions required")
S = (F(1, 2), F(17, 32))
BASE = (0, 45480882, 65711170, 0, 0, 0, 2510153, 0, 0, 54837458, 0, 0)
B0, N0 = 57347611, 166029510


def scales(s, k=1):
    h = s + (1-s)*2**k
    x = (h-s)/2
    w, y, c, z = (BASE[i]*h/B0 for i in (1, 2, 6, 9))
    b, p, n = 2*(h-w), w+z, h*N0/B0
    assert z+c == h and n == p+y and 3*w == 2*(c+y)
    assert 3*x < 2*w and 3*(c+y) < 2*n
    assert 2*y > p+c and p+c-y < h and p > c+y
    if k == 1:
        assert x == 1-s and 1 >= 2*x and x > c and b > x and b < 2*x
        assert 3*x+b < 2*h and 2*x+b > 1
        assert 1-x+b > F(11, 10)
        assert 1-x+(b+F(7, 25))/2 < F(49, 50)
        assert y/2 < F(87, 100)
        assert p+c-y < F(49, 50)
        assert 2*c+y+F(1, 10) < F(49, 25)
        assert 2-2*c-y > F(7, 50)
        assert c+2*y-p > 2*c and y > 1
        print("profile", s, "join", 1-x+b, "area", p+c-y,
              "energy headroom", 2-2*c-y)
    else:
        assert x > s and x+b > 1 and p+c-y > 1
        assert y/2 > 1
    return x, h, w, y, c, z, b, n


def tails(xs):
    r, out = F(0), []
    for x in reversed(xs):
        r += F(1, x*x)
        out.append(r)
    return out[::-1]


def cells(xs):
    return (xs[0] >= 2 and all(a < b for a, b in zip(xs, xs[1:]))
            and all(F(1, x*x) <= r < F(1, (x-1)**2)
                    for x, r in zip(xs, tails(xs))))


@lru_cache(None)
def primes(n):
    ans = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            ans.append(p)
            while n % p == 0:
                n //= p
        p += 1 if p == 2 else 2
    return tuple(ans + ([n] if n > 1 else []))


def least(r):
    d, m = r.denominator, 1
    for p in primes(d):
        while d % p == 0:
            m *= p
            d //= p
            if d % p == 0:
                d //= p
    assert d == 1
    return m


def lock(xs, ms):
    # [EXACT COMPUTATION] Evaluate every square row on the same lift.
    L, N = lcm(*xs[:-1]), xs[-1]
    T = gcd(L, N)
    a = N//T
    if gcd(a, L//T) != 1 or not cells(xs) or ms[-1] != N:
        return False
    D = 1
    for r, m in zip(tails(xs), ms):
        if m % a or L % (m//a):
            return False
        C = m//a
        H, J = C*C*(r-F(1, N*N)), F(C*C, T*T)
        d = H.denominator
        if d != (T//gcd(T, C))**2 or gcd(a, d) != 1 or (d*J).denominator != 1:
            return False
        if (H.numerator*a*a + int(d*J)) % d:
            return False
        A = H*a*a+J
        if A != m*m*r or A.denominator != 1 or any(A % (p*p) == 0 for p in primes(m)):
            return False
        D = lcm(D, d)
    return D == (N//gcd(*ms))**2


def step(A, M):
    x = isqrt((M*M-1)//A)+1
    return x, A*x*x-M*M, M*x


def complete(A, M):
    xs = []
    for i in range(4):
        x, A, M = step(A, M)
        if x < 2 or (xs and xs[-1] >= x):
            return None
        xs.append(x)
        if not A:
            return tuple(xs) if i == 3 else None
    return None


def audit(xs):
    ms = tuple(map(least, tails(xs)))
    assert lock(xs, ms)
    aa = [int(m*m*r) for m, r in zip(ms, tails(xs))]
    assert complete(aa[0], ms[0]) == xs
    steps = []
    for i, x in enumerate(xs[:-1]):
        f = gcd(ms[i], ms[i+1])
        u, v = ms[i]//f, ms[i+1]//f
        d = x//(u*v)
        e = f//d
        assert x == d*u*v and f == d*e and gcd(e, u*v) == gcd(aa[i+1]*u, v) == 1
        assert aa[i]*v*v == e*e+aa[i+1]*u*u
        assert ms[i]*x == d*u*u*ms[i+1]
        steps.append((d, e, u, v))
    for i in (0, 1):
        b, g = (d*u*u for d, e, u, v in steps[i:i+2])
        assert aa[i]*xs[i]**4+(b*g)**2*aa[i+2] == b*b*aa[i+1]*(xs[i]**2+xs[i+1]**2)
    (d1, e1, u1, v1), (d, e, u, v), (f, X, T, V) = steps
    J = gcd(v, T)
    R, H = gcd(v//J, f), gcd(T//J, d)
    L = gcd(d//H, f//R)
    W, K, D, E = v//(J*R), T//(J*H), d//(H*L), f//(R*L)
    t = e//(E*K)
    assert ms[1] == H*L*D*E*K*t*u and e == E*K*t
    assert X == D*W*t and T == J*H*K and gcd(X, T) == 1
    assert xs[1:] == (H*L*D*u*J*R*W, R*L*E*J*H*K*V, R*L*E*D*W*t*V)
    for m, l, r in ((J, E*K*V, D*u*W), (W, E*t*V, H*u*J), (V, X, T)):
        assert gcd(m, l*r) == 1 and (l*l+r*r) % (m*m) == 0
    assert gcd(J, W*V) == gcd(W, V) == 1 and gcd(E, u) == 1
    if V > 1:
        i = X*pow(T, -1, V*V) % (V*V)
        j = (i*T-X)//(V*V)
        assert (i*i+1) % (V*V) == 0 and gcd(j, T) == 1
        assert F(i, V*V)-F(j, T) == F(X, T*V*V)
    return ms, aa, (d1, u1, v1, J, W, V, R, D, E, K, u, H, t, L)


def band(j, r):
    # [EXACT COMPUTATION] Two extra binary orders below and above a log bin.
    t = int(j*r)
    return 1 << max(0, t-2), 1 << (t+3)


def inside(v, j, r):
    lo, hi = band(j, r)
    return lo <= v < hi


def search(s, profile):
    x, h, w, y, c, z, b, n = profile
    stats = []
    accepted = set()
    for j in range(2, 10):
        Y = 1 << j
        alo, ahi = band(j, 2*s)
        prefixes = hits = kept = 0
        for m in range(Y, 4*Y):
            for P in range(max(2, band(j, x)[0]), band(j, x)[1]):
                if P > 4*m:
                    continue
                # [EXACT COMPUTATION] Recover the actual first loss from (m,P).
                # d*u = gcd(m,P); enumerate u and recover d.
                f = gcd(m, P)
                if f > 49:
                    continue
                for u in range(1, 8):
                    if f % u or f//u >= 8 or gcd(u, P//f) != 1 or gcd(m//f, u*P//f) != 1:
                        continue
                    v, e = P//f, m//f
                    if not inside(v, j, x):
                        continue
                    lo, hi = band(j, b)
                    # [EXACT COMPUTATION] B in the forced residue, not sampled.
                    B0r = (-e*e*pow(u*u, -1, v*v)) % (v*v)
                    for B in range(lo+(B0r-lo) % (v*v), hi, v*v):
                        A = (e*e+B*u*u)//(v*v)
                        if (P-1)**2*A >= m*m or not (alo <= A < 2*ahi):
                            continue
                        if any(A % (p*p) == 0 for p in primes(m)):
                            continue
                        m2 = e*P//u
                        if not inside(m2, j, h) or any(B % (p*p) == 0 for p in primes(m2)):
                            continue
                        prefixes += 1
                        xs = complete(A, m)
                        if not xs:
                            continue
                        hits += 1
                        N = xs[-1]
                        a = N//gcd(N, lcm(*xs[:-1]))
                        if not Y <= a <= 2*Y:
                            continue
                        ms, aa, coords = audit(xs)
                        assert ms[:2] == (m, m2) and aa[:2] == [A, B]
                        logs = (0, 0, x, 0, w, y, 0, 0, 0, c, 0, 0, z, 0)
                        more = (w, y+c, n, h+w, 2*(w+z-y))
                        if (all(inside(t, j, r) for t, r in zip(coords, logs))
                            and all(inside(t, j, r) for t, r in zip(xs[1:]+(ms[2], aa[2]), more))):
                            assert (j, xs) not in accepted
                            accepted.add((j, xs))
                            kept += 1
        stats.append((Y, prefixes, hits, kept))
    assert (2, (2, 5, 13, 910)) in accepted
    # [EXACT COMPUTATION] The reported sample has a != M1 and d1 > 1.
    assert audit((2, 5, 13, 910))[:2] == ((14, 14, 70, 910), [58, 9, 29, 1])
    assert 910//gcd(910, lcm(2, 5, 13)) == 7
    print("search", s, stats)
    return stats


def circle(q):
    return min(q % 1, (-q) % 1)


def energy_test(M, D, Z):
    # [EXACT COMPUTATION] Triangular overlap and independent sweep integration.
    rho = F(Z, D*M*M)
    assert 8*D*D*rho < 1 and 4*rho <= F(1, 2)
    phases = []
    for m in range(M, 2*M):
        if m % 2 == 0:
            continue
        for u in range(m):
            if (u*u+1) % m == 0:
                i = (u-(u*u+1)*pow(2*u, -1, m*m)) % (m*m)
                assert (i*i+1) % (m*m) == 0
                phases.append((m, i, F(i, m*m)))
    centers = [F(j, t) for t in range(D, 2*D) for j in range(t) if gcd(j, t) == 1]
    N, R = len(phases), len(centers)
    assert R <= 2*D*D and all(circle(a-b) > 2*rho for a in centers for b in centers if a != b)
    E = (sum(max(0, 4*rho-circle(a-b)) for _, _, a in phases for _, _, b in phases)
         - (4*rho*N)**2)/(2*rho)
    cuts = sorted({F(0), F(1)} | {(a+sign*2*rho) % 1 for _, _, a in phases for sign in (-1, 1)})
    integral = F(0)
    for l, r in zip(cuts, cuts[1:]):
        height = sum(circle(a-(l+r)/2) <= 2*rho for _, _, a in phases)
        integral += (r-l)*(height-4*rho*N)**2
    assert E >= 0 and integral == 2*rho*E
    exact = set()
    for m, i, a in phases:
        pairs = [(t, (i*t) % (m*m)) for t in range(D, 2*D)]
        for t, X in pairs:
            if 0 < X <= Z and gcd(t, X) == 1:
                j = (i*t-X)//(m*m)
                assert F(j, t) % 1 in centers and circle(a-F(j, t)) <= rho
                exact.add((m, t, X))
        assert sum(0 < X <= Z and gcd(t, X) == 1 for t, X in pairs) <= 1
    brute = {(m, t, X) for m in range(M, 2*M) for t in range(D, 2*D)
             for X in range(1, Z+1) if gcd(X, t) == 1 and (X*X+t*t) % (m*m) == 0}
    assert exact == brute
    for shift in [F(k, 17) for k in range(17)]+[F(1, 3), F(1, 2)]:
        count = sum(circle(a-b-shift) <= rho for _, _, a in phases for b in centers)
        assert max(0, count-4*rho*R*N)**2 <= R*E
        if not shift:
            assert len(exact) <= count <= N
    # [EXACT COMPUTATION] Integrate the translated count by endpoint events.
    events = Counter()
    height = 0
    for _, _, a in phases:
        for b in centers:
            l, r = (a-b-rho) % 1, (a-b+rho) % 1
            height += int(l > r)
            events[l] += 1
            events[r] -= 1
    total = last = F(0)
    for at in sorted(events):
        total += height*(at-last)
        last = at
        height += events[at]
    assert total+height*(1-last) == 2*rho*N*R
    return N, len(exact)


def prefix_test():
    # [EXACT COMPUTATION] A unit residue over P^2 depends on its reduction mod P.
    cases = 0
    for P in (5, 13, 17, 25, 65, 85, 125):
        roots = Counter((-r*r) % (P*P) for r in range(P*P) if gcd(r, P) == 1)
        small = Counter((-r*r) % P for r in range(P) if gcd(r, P) == 1)
        assert all(roots[B] == small[B % P] for B in range(P*P))
        for r in range(1, 9):
            if gcd(r, P) == 1:
                assert sum(small[(r*r*j) % P] for j in range(P)) == sum(small.values())
        for bound in (P, 2*P, 3*P):
            for B in range(bound, 2*bound):
                if not roots[B] or any(B % (p*p) == 0 for p in primes(B)):
                    continue
                for a in range(P*P, 2*P*P):
                    if (a*a+B) % (P*P):
                        continue
                    A = (a*a+B)//(P*P)
                    assert least(F(A, a*a)) == a and least(F(B, (a*P)**2)) == a*P
                    assert step(A, a) == (P, B, a*P)
                    cases += 1
    assert cases == 1026
    return cases


def arbitrary_locks(profile):
    # [EXACT COMPUTATION] Distinct, occupied primitive slopes for varying RHS.
    x, h, w, y, c, z, b, n = profile
    for j in (8, 9, 10):
        M, D, Z = (2**int(j*r) for r in (y, c, w+z))
        D *= 2
        L = Z//(D*M)
        assert L and 8*D*(2*Z+1) < M*M
        hits = set()
        for m in range(M+1, 2*M, 2):
            X = 1+D*m*L
            r = X*pow(D, -1, m*m) % (m*m)
            assert Z <= 2*X <= 4*Z+2 and gcd(X, D*m) == 1
            assert (X*X-r*r*D*D) % (m*m) == 0
            hits.add(X)
        assert len(hits) == M//2


def regress():
    # [EXACT COMPUTATION] Twice-cubic, longer ladders and smaller clearer.
    t, u = 5, 1
    ladders = 0
    for seed in range(1, 30):
        assert t*t+1 == 26*u*u
        for k in (range(5) if seed <= 4 else (1,)):
            z, v, ds = t, u, []
            for i in range(k):
                d = 4*z*z+3
                ds.append(d)
                z, v = z*d, v*(4*z*z+1)
            L = 4*z*z+3
            b, g = z*L, 2*v*(4*z*z+1)
            xs = tuple(3**(k-1-i)*d for i, d in enumerate(ds))+(6*z, g, g*b)
            assert 2*(b*b+1) == 13*g*g and cells(xs)
            C = 9**k
            P = C*(L*L+234)+sum(36*9**(i+1)*(b//d)**2 for i, d in enumerate(ds))
            assert gcd(P, prod(ds)**2) == prod(ds)
            assert tails(xs)[0] == F(P, 36*C*b*b)
            if k == 1:
                assert tails(xs)[0] == F((36*t*t+1)*L*L+234, 36*b*b)
                if seed == 29:
                    assert ds[0] % 361 == 0 and (tails(xs)[0]*(6*b//19)**2).denominator == 1
            else:
                ladders += 1
        t, u = 51*t+260*u, 10*t+51*u
    assert ladders == 16
    pell = 0
    for D, b, g, r, s in ((2, 1, 1, 3, 2), (26, 5, 1, 51, 10)):
        for _ in range(15):
            b, g = r*b+D*s*g, s*b+r*g
            if g <= 8:
                continue
            xs = (5, 8, g, g*b)
            assert b*b+1 == D*g*g and tails(xs)[2] == F(D, b*b) and cells(xs)
            if D == 2:
                assert lock_small_pell(xs, b, g)
            pell += 1
    for R in range(3, 9):
        xs = [5]
        while len(xs) < R-1:
            xs.append(xs[-1]**2)
        f = xs[-1]
        for j in range(8):
            q = f+25*j+7
            N = f*q
            word = tuple(xs)+(N,)
            A = tails(word)[0]*N*N
            assert q % 25 == 7 and cells(word) and A.denominator == 1
            assert A % 25 == 0 and gcd(int(A), q) == 1
    assert not cells((5, 25, 625, 4375))
    for t in (31, 32, 33):
        assert lock((5, 35, 7*t), (7*t, 35*t, 7*t))
    assert lock((65, 565, 83330), (5*113*1282, 13*113*1282, 83330))
    assert not lock((2, 5, 13, 910), (28, 14, 70, 910))
    assert not lock((2, 5, 13, 910), (14, 70, 70, 910))
    assert not lock((2, 5, 13, 1040), (16, 16, 80, 1040))
    for xs in ((2, 5, 13, 910), (3, 7, 21, 672), (13, 63, 518, 60606),
               (9, 396, 8140, 952380), (2, 3, 6, 24)):
        audit(xs)
    return pell


def lock_small_pell(xs, b, g):
    # [EXACT COMPUTATION] No factorization of an unbounded Pell denominator.
    ms = (40*b, 8*b, b, g*b)
    return all((r*m*m).denominator == 1 and gcd(int(r*m*m), m) == 1
               for r, m in zip(tails(xs), ms))


def shadows():
    count = 0
    for D, p, q in ((7, 881, 6497441), (8, 449, 3824669), (11, 241, 571633)):
        assert (p*p-1) % (10*D*D) == (q*q+D*D) % (p*p) == 0
        j = next(pow(h, (q-1)//4, q) for h in range(2, q)
                 if pow(h, (q-1)//2, q) == q-1)
        j = (j-(j*j+1)*pow(2*j, -1, q*q)) % (q*q)
        base = p*j % (q*q)
        base += q*q*((3-base)*pow(q*q, -1, 10) % 10)
        for k in range(1, 5):
            u = base+10*k*q*q
            xs, ys = (3, D), (3, D*p, p*q, q*u)
            x, y = tails(xs), tails(ys)
            assert cells(xs) and cells(ys) and x[0]-y[0] == x[1]-y[1] > 0
            delta = u*u*(x[0]-y[0])
            assert delta.denominator == 1 and delta % 10 == 0 and gcd(int(delta), u) == 1
            assert x[0]-sum((F(1, t*t) for t in ys[:-1]), F(0)) != F(1, ys[-1]**2)
            count += 1
    return count


if __name__ == "__main__":
    for s in S:
        profile = scales(s)
        for k in range(2, 41):
            scales(s, k)
        arbitrary_locks(profile)
        x, h, w, y, c, z, b, n = profile
        j = 4
        M, D, Z = 3*2**int(j*y), 2**int(j*c), 2**int(j*(w+z))
        print("profile energy", s, M, D, Z, energy_test(M, D, Z))
        stats = search(s, profile)
        assert sum(a[-1] for a in stats) == 1
    print("minimal prefix checks", prefix_test())
    energies = [energy_test(m, d, (m*m-1)//(9*d))
                for m in (20, 45, 70, 100) for d in range(1, 5)]
    assert sum(v for _, v in energies) == 9 and any(not v for _, v in energies)
    print("energy boxes", len(energies), "primitive hits", sum(v for _, v in energies))
    print("twice-cubic 29; other ladders 16; dense 48; Pell", regress(), "shadows", shadows())
    print("[EXACT COMPUTATION] PASS")
