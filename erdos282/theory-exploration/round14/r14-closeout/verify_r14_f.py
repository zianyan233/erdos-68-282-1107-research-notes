# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Finite exact checks for R14-F. Run with python3 -B, assertions enabled."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import gcd, isqrt, lcm, prod

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def square(a):
    return a >= 0 and isqrt(a)**2 == a


@lru_cache(maxsize=20000)
def factor(a):
    assert a > 0
    out = []
    p = 2
    while p*p <= a:
        if a % p == 0:
            k, a = strip(a, p)
            out.append((p, k))
        p = 3 if p == 2 else p+2
    if a > 1:
        out.append((a, 1))
    return tuple(out)


def strip(a, p):
    assert a
    e = 0
    while a % p == 0:
        a //= p
        e += 1
    return e, a


def sf(a):
    return prod(p for p, e in factor(a) if e % 2)


def chi(a, p):
    z = pow(a, (p-1)//2, p)
    assert p > 2 and z in (1, p-1)
    return 1 if z == 1 else -1


def split(a, p):
    e, u = strip(a, p)
    return e % 2 == 0 and (u % 8 == 1 if p == 2 else chi(u, p) == 1)


def hilbert(a, b, p):
    i, u = strip(a, p)
    j, v = strip(b, p)
    if p == 2:
        h = (u-1)//2 * ((v-1)//2) + i*((v*v-1)//8) + j*((u*u-1)//8)
        return (-1)**(h % 2)
    return (-1)**(i*j*((p-1)//2) % 2)*chi(u, p)**(j % 2)*chi(v, p)**(i % 2)


def local_tables():
    for i, j, u, v in product(range(2), range(2), range(1, 8, 2), range(1, 8, 2)):
        a, b = (1 << i)*u, (1 << j)*v
        if i == j == 1:
            # Divide the original equation by 2 after X=2W.
            ok = any((2*x*x-u*y*y-v*z*z) % 8 == 0
                     for x, y, z in product(range(4), repeat=3) if y*z % 2)
        else:
            ok = any((x*x-a*y*y-b*z*z) % 8 == 0
                     for x, y, z in product(range(4), repeat=3)
                     if x % 2 or (a*y) % 2 or (b*z) % 2)
        assert ok == (hilbert(a, b, 2) == 1)
    ps = [p for p in range(3, 100, 2) if factor(p) == ((p, 1),)]
    for p in ps:
        assert chi(-1, p) == (-1)**((p-1)//2)
        assert chi(2, p) == (-1)**((p*p-1)//8)
        for q in ps:
            if p < q:
                assert chi(p, q)*chi(q, p) == (-1)**((p-1)*(q-1)//4)
    print("local tables: 64 dyadic cases;", len(ps)*(len(ps)-1)//2, "odd prime pairs")


def sign_tables():
    letters = lambda row: ''.join('+' if x == 1 else '-' for x in row)
    count = 0
    for d in range(2, 8):
        base = list(product((1, -1), repeat=d))
        rows = [x+(prod(x),) for x in base]
        assert set(rows) == {x for x in product((1, -1), repeat=d+1) if prod(x) == 1}
        if d == 2:
            assert list(map(letters, base)) == "++ +- -+ --".split()
            for a, b in product(range(-8, 9), repeat=2):
                assert sum(max(0, i*a+j*b) for i, j in base) == 2*max(abs(a), abs(b))
            assert list(map(letters, rows)) == "+++ +-- -+- --+".split()
            assert [letters((a*b, b*c)) for a, b, c in rows] == "++ -+ -- +-".split()
        if d == 3:
            assert list(map(letters, rows)) == "++++ ++-- +-+- +--+ -++- -+-+ --++ ----".split()
        for j in range(d+1):
            assert sum(x[j] for x in rows) == 0
            for k in range(d+1):
                assert sum(x[j]*x[k] for x in rows) == len(rows)*(j == k)
        for co in product(range(-2, 3), repeat=d+1) if d <= 3 else [(1,)*d+(d,)]:
            vals = [sum(a*b for a, b in zip(co, x)) for x in rows]
            mass = sum(max(z, 0) for z in vals)
            assert 2*mass == sum(map(abs, vals))
            assert 2*mass >= len(rows)*max(map(abs, co))
            for j in range(d+1):
                assert sum(x[j]*z for x, z in zip(rows, vals)) == len(rows)*co[j]
            count += 1
    print("signs: pair, parity lengths 3..8; Fourier weight vectors:", count)


def step(M, V):
    """No floating point, no strict continuation through an endpoint."""
    n = isqrt(M*M//V)+1
    if (n-1)**2*V == M*M:
        return None
    assert n >= 8 and (n-1)**2*V < M*M < n*n*V
    g = gcd(M, n)
    s, t = M//g, n//g
    L, U = lcm(M, n), t*t*V-s*s
    assert gcd(s, t) == gcd(t, U) == 1 and U > 0
    assert L == g*s*t == n*s == M*t and L % (s*t) == 0
    assert F(U, L*L) == F(V, M*M)-F(1, n*n)
    assert g*g*U < 2*n*V
    return (M, V, n, g, s, t, L, U)


def eliminate(row):
    M, V, n, g, s, t, L, U = row
    # Monic polynomial of the carry: evaluate its norm and trace.
    assert F(n*n)-F(M*M, V) == F(g*g*U, V)
    assert F(g*g*U, V)-2*n+1 < 0
    # A resultant of two even quadratics, by their two-by-two factor.
    X = F(M*M, V)
    for y in (0, 1, n, -n-1):
        r = (n*n*y*y-(y*y+n*n)*X)**2
        assert r == (F(g*g, V)*(U*y*y-L*L))**2
    if not square(V):
        tr = F(2*(n*n*V+M*M), g*g*U)
        assert tr == 2+F(4*s*s, U)
        assert tr*tr-4 == F(16*V*(s*t)**2, U*U)


def transport(row):
    M, V, n, g, s, t, L, U = row
    A, B = sf(V), sf(U)
    for p in {2} | {p for v in (L, V, U) for p, _ in factor(v)}:
        a, u = strip(V, p)
        b, w = strip(U, p)
        c, r = strip(s, p)
        d, z = strip(t, p)
        assert c-d == strip(M, p)[0]-strip(n, p)[0]
        if d:
            assert not c and not b and (U+s*s) % (p**(2*d)) == 0
        elif a != 2*c:
            assert b == min(a, 2*c)
        else:
            assert b == a+strip(t*t*u-r*r, p)[0]
        assert hilbert(V, -U, p) == hilbert(A, -B, p) == 1
        assert hilbert(A, B, p) == hilbert(A, -1, p)
        if p > 2:
            if b % 2 and not a % 2:
                assert chi(A, p) == 1
            if a % 2 and not b % 2:
                assert chi(-B, p) == 1
            if a*b % 2:
                assert a == b < 2*c and chi((A//p)*(B//p), p) == 1
        if b % 2 and not a % 2:
            assert 2*c == a < b


def two(r, q):
    M, V, n, g, s, t, L, U = r
    L1, U1, m, h, S, T, _, Z = q
    assert (L, U) == (L1, U1)
    # Centered norm, exact cancellation, no rounding replacement.
    d = 4*V*U*m*m-g*g*(2*V*t*t-U)**2
    assert d == 4*V*Z*h*h-g*g*U*U
    assert U*m*m-L*L == h*h*Z
    assert F(g*g*(2*V*t*t-U)**2, 4*V*U)-F(L*L, U) == F(g*g*U, 4*V)
    if not square(V*U):
        assert d and abs(d) >= gcd(g, h)**2 and abs(d) < 4*V*U*(2*m+1)
    common = gcd(s*t, S)
    bad, allowed, keep = 1, 1, 1
    for p, e in factor(s*t):
        k = min(e, strip(S, p)[0])
        a = V if s % p == 0 else -1
        if k:
            assert (Z-((t*T)**2*V if a == V else -(s*T)**2)) % p**(2*k) == 0
        if split(U*Z, p) and split(a*Z, p):
            allowed *= p**e
            keep *= p**k
        else:
            bad *= p**k
            assert 2*k <= strip(Z, p)[0]+2*(p == 2)
    assert keep*bad == common and 4*Z % (bad*bad) == 0
    assert S <= g*common and keep <= allowed
    local = prod(p**e for p, e in factor(L) if split(U*Z, p))
    assert m < 10*local**2
    assert m < 10*g*g*keep**2
    assert (40*V*keep**2)**2 > n*U*U
    if square(V*U*Z):
        A, B = sf(V), sf(U)
        assert all(p % 4 != 3 for p, _ in factor(A))
        assert g % (B//gcd(A, B)) == 0 and square(U//gcd(U, L*L))
        for p, e in factor(U):
            if e % 2:
                assert strip(L, p)[0] > e//2
                if strip(V, p)[0] % 2:
                    assert strip(s, p)[0] > e//2 >= strip(S, p)[0]
                else:
                    assert strip(S, p)[0] > e//2 >= strip(s, p)[0]
                if p > 2 and V % p:
                    assert chi(A, p) == 1
        if not square(V*U):
            assert allowed <= prod(p**e for p, e in factor(s*t) if split(V, p))
    return d, allowed, keep


def sweep():
    edges = changes = neg = bursts = 0
    for M in range(12, 161):
        for V in range(2, 66):
            if M*M <= 49*V:
                continue
            r = step(M, V)
            if not r:
                continue
            edges += 1
            eliminate(r)
            transport(r)
            q = step(*r[-2:])
            if not q:
                continue
            d, allowed, _ = two(r, q)
            if not square(V*r[-1]) and not square(r[-1]*q[-1]):
                changes += 1
                neg += d < 0
                if allowed == 1:
                    bursts += 1
    print("grid: strict edges, double changes, negative norms, P=1 changes:",
          edges, changes, neg, bursts)


def joint_norm(m, ell, b0, b1, P0, P1):
    # Basis 1, sqrt(P0), sqrt(P1), sqrt(P0*P1); no floating point.
    squares = [1, P0, P1, P0*P1]
    acc = [1, 0, 0, 0]
    for sigma, tau in product((1, -1), repeat=2):
        a, b = F(sigma*b0, P0), F(tau*b1, P1)
        row = [m*ell, -a*ell, -b*m, a*b]
        nxt = [0]*4
        for i, j in product(range(4), repeat=2):
            nxt[i ^ j] += acc[i]*row[j]*squares[i & j]
        acc = nxt
    assert acc[1:] == [0, 0, 0]
    return acc[0]


def unroll(rows):
    # Resultant recursion versus clearing the rational prefix in one step.
    X0 = F(rows[0][0]**2, rows[0][1])
    prefix, denom, scale, degree = F(0), 1, F(1), 1
    for r in rows:
        M, V, n, g, s, t, L, U = r
        E = F(n*n)-F(M*M, V)
        scale = scale**2*E**(2*degree)
        degree *= 2
        prefix += F(1, n*n)
        denom *= n*n
        nxt = step(L, U)
        if nxt is None:
            # The next affordable root is exact, not a fourth strict debit.
            z = isqrt(L*L//U)
            assert z*z*U == L*L and r is rows[-1]
        else:
            z = nxt[2]
        val = scale*(z*z-F(L*L, U))**degree
        raw = denom*((1-X0*prefix)*z*z-X0)
        if nxt is None:
            assert raw == val == 0
        else:
            assert raw > 0 and val == raw**degree
    assert degree == 8


def chains():
    # R14-RT-F §3.2: the three strict inputs do not ensure a strict evaluation.
    rows = []
    M, V = 336, 2255
    for root in (8, 16, 48):
        r = step(M, V)
        assert r is not None and r[2] == root
        rows.append(r)
        M, V = r[-2:]
    assert (M, V) == (336, 1) and step(M, V) is None
    unroll(rows)
    data = []
    for D, v in [(3381, 8), (147, 8), (4326, 2), (8385, 10), (23, 8), (18, 3), (19, 7)]:
        M, V = D, v
        rows = []
        for _ in range(3):
            r = step(M, V)
            eliminate(r)
            transport(r)
            rows.append(r)
            M, V = r[-2:]
        unroll(rows)
        x, y = two(*rows[:2]), two(*rows[1:])
        U, Z = rows[0][-1], rows[1][-1]
        assert not any(square(z) for z in (v, U, Z, v*U, U*Z, v*Z))
        # Clear the two quadratic centers and take the four conjugates.
        b0 = rows[0][3]*(2*v*rows[0][5]**2-U)
        b1 = rows[1][3]*(2*U*rows[1][5]**2-Z)
        P0, P1 = 4*v*U, 4*U*Z
        m, l = rows[1][2], rows[2][2]
        norm = joint_norm(m, l, b0, b1, P0, P1)
        assert norm == F(x[0]*y[0], P0*P1)**2
        assert square(v*U*Z) == (D in (3381, 4326, 8385))
        if D == 3381:
            assert all(r[1]**10 < r[2]**3 for r in rows)
            assert (m, l, x, y[0]) == (36660, 6091686, (35542751, 49, 49), 34960670496)
        if D == 147:
            assert (U, Z, m) == (23, 2123, 1594)
        if D == 23:
            assert x[0] == -10641
        if D == 18:
            assert (sf(v), sf(U), chi(sf(v), 13)) == (3, 39, 1)
            assert hilbert(v, U, 3) == -1
        if D == 19:
            assert strip(U, 3)[0] == 1 and rows[0][-2] % 3
        data.append((D, U, Z, V))
    print("linked (D,U,Z,W):", data)


def exclusions():
    # Both edges exist separately even at the SAME middle lift.
    r, q = step(66, 10), step(18, 6)
    assert r[2:] == (21, 3, 22, 7, 462, 6) and q[2:] == (8, 2, 9, 4, 72, 15)
    for row in (r, q):
        transport(row)
    assert square(10*6*15) and 462**2 % 6 == 0
    assert all(not split(10, p) for p in (2, 7, 11))
    assert 462**2 > 6*(10*3**2)**2
    actual = step(462, 6)
    assert actual[2] == 189 and actual[-1] == 2
    # p=3 isolates the middle class in a true five-cut window.
    M, V = 17, 5
    lifts, orders = [], []
    for _ in range(5):
        lifts.append(V)
        orders.append(strip(V, 3)[0]-2*strip(M, 3)[0])
        M, V = step(M, V)[-2:]
    assert lifts == [5, 31, 879, 2591, 5658079] and orders == [0, 0, 1, 0, 0]
    assert all(not square(879*prod(v**e for v, e in zip(lifts[:2]+lifts[3:], mask)))
               for mask in product((0, 1), repeat=4))
    print("forbidden splice: 10 -> 6 -> 15, actual 2; five-cut 3-orders:", orders)


def unit(a):
    # Search only for a certificate; the equality itself is checked.
    r = isqrt(a)
    x, d, c = 0, 1, r
    p, P, q, Q = 0, 1, 1, 0
    for _ in range(100000):
        p, P, q, Q = P, c*P+p, Q, c*Q+q
        if P*P-a*Q*Q == 1:
            return P, Q
        x = d*c-x
        d = (a-x*x)//d
        c = (r+x)//d
    raise AssertionError("no certificate")


def unlinked():
    v = 2
    seen = {2}
    out = [sf(v)]
    old = None
    for _ in range(8):
        u = 4*v-1
        a, b = unit(v)
        s, t = 1, 2
        while t < max(u, v)**64:
            s, t = a*s+v*b*t, b*s+a*t
        r = step(s, v)
        assert r[2:] == (t, 1, s, t, s*t, u)
        m = step(s*t, u)[2]
        assert v**64 <= t and u**64 <= m
        assert old != s
        old = s*t
        news = {p for p, j in factor(u) if j % 2}
        assert news-seen
        seen |= {p for p, _ in factor(u)}
        assert all(hilbert(v, -u, p) == 1 for p in seen)
        out.append(sf(u))
        v = u
    print("unlinked: rank 9; endpoint exponent <= 1/64; kernels:", out)


def sparse():
    sizes = []
    for j in range(1, 5):
        k, t = 19+240*j*j, 17**j
        s = 3**k
        b = 1
        for e in range(1, 2*j):
            a = 17**e
            f = b*b+1+s*s
            assert f % a == 0
            b += a*((-(f//a)*pow(2*b, -1, 17)) % 17)
        b += t*t*next(r for r in range(105) if (b+r*t*t) % 15 == 1 and (b+r*t*t) % 7 == 0)
        U, Z = b*b+1, b*b-24
        assert Z > 0 and (s*s+U) % (t*t) == 0
        V = (s*s+U)//(t*t)
        assert [[chi(v, p) for v in (V, U, Z)] for p in (3, 5, 7)] == [
            [-1, -1, 1], [1, -1, -1], [-1, 1, 1]]
        assert not split(U*Z, 3) and not split(U*Z, 17)
        g, T = 5, 1
        while g <= s*t*Z:
            g, T = (2*b*b+1)*g+2*b*U*T, 2*b*g+(2*b*b+1)*T
        assert g*g-U*T*T == -Z
        r = step(g*s, V)
        q = step(*r[-2:])
        w = step(*q[-2:])
        assert r[2:] == (g*t, g, s, t, g*s*t, U)
        assert q[2:6] == (s*t*T, s*t, g, T) and w[1] == Z
        # All prime powers in st checked without factoring large lifted values.
        assert gcd(s*t, g) == 1 and 1600*V*V > r[2]*U*U
        assert q[2] < 10*g*g
        sizes.append((j, b, r[2].bit_length(), q[2].bit_length()))
    print("P=1 linked (j,b,n bits,m bits):", sizes)


def odd():
    heads = (8, 11, 16, 13, 16, 11, 8, 13, 8)
    seeds = (63081551245, 362129395029389)
    assert (seeds[1]-seeds[0]) == 134*176*123904**2
    out = []
    for B in seeds:
        b = B
        residues, fees = [], []
        for a, r in zip(heads, heads[1:]):
            residues.append(b % 13)
            fees.append(gcd(r, b*b))
            c, mod = divmod(b*(b+r), a)
            assert not mod
            assert b*b-a*c == -b*r
            assert all(hilbert(-b*r, a*c, p) == 1 for p in (2, 11, 13))
            if B == seeds[0]:
                assert (b+r) % a == 0 and ((b+r)//a) % 2 and fees[-1] == 1
            b = c
        out.append((residues, F(b-B, B*B).denominator, fees[2]))
    assert out == [([11, 1, 11, 10, 9, 8, 1, 5], 1, 1), ([0]*8, 13, 13)]
    print("Odd (13 residues, quotient denominator, row-2 fee):", out)


if __name__ == "__main__":
    sign_tables()
    local_tables()
    sweep()
    chains()
    exclusions()
    unlinked()
    sparse()
    odd()
    print("[EXACT COMPUTATION] R14-F PASS (finite checks only)")
