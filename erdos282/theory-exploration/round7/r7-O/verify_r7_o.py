# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""R7-O finite controls only. No search of the index-5 minimum tree."""
from fractions import Fraction as F
from math import gcd, isqrt, lcm, prod

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def exact(n, d):
    q, r = divmod(n, d)
    assert r == 0
    return q


def trace(a, b, count, step=2):
    data = []
    previous = 1
    for i in range(count):
        assert gcd(a, b) == gcd(step, b) == 1 and b > 3*a
        n = (b+a-1)//a
        n += (1-n) % step
        d = a*n-b
        assert previous < n and 0 < d < step*a
        g = gcd(d, b*n)
        assert g == gcd(d, b*b)
        x, s = F(b, a), F(d, a)
        data.append((a, b, n, d, g))
        a, b = exact(d, g), exact(b*n, g)
        assert F(b, a) == x+x*x/s
        assert 1/x-F(1, n) == F(a, b)
        previous = n
    return data, (a, b)


def pauzner():
    # Finite residue tables from the two sides of the divisions by 10 and 7.
    def q3(c):
        u = c*c*(36*c*c+1)
        return u*(9*u+1)

    def k5(v):
        u = v*(40*v+1)
        return u*(45*u+2)

    for c in range(175):
        q = q3(c)
        assert q % 2 == 0
        if c % 7 == 6:
            assert q % 7 == 3
        if c % 5 == 0 or c % 25 == 18:
            assert q % 25 == (0 if c % 5 == 0 else 10)
    for v in range(35):
        k = k5(v)
        if v % 7 == 1:
            assert k % 7 == 1
        if v % 5 in (0, 1):
            assert k % 5 == (0 if v % 5 == 0 else 2)
    for k in range(175):
        if k % 7 == 1:
            cp = exact(36*k*k+5*k+1, 7)
            assert cp % 7 == 6
            if k % 5 == 0:
                assert cp % 25 == 18
            if k % 5 == 2:
                assert cp % 5 == 0
    for c in (20, 118):
        assert c % 7 == 6 and (c % 5 == 0 or c % 25 == 18)
        k = k5(exact(q3(c), 10))
        cp = exact(36*k*k+5*k+1, 7)
        rows, out = trace(1, 6*c-1, 6, 3)
        assert [a for a, *_ in rows] == list(range(1, 7))
        assert [v[-1] for v in rows] == [1]*5+[7]
        assert all(d == a+1 for a, b, n, d, g in rows)
        assert out == (1, 6*cp-1) and cp > c
        assert all(b % 7 == 0 for a, b, n, d, g in rows)
        assert out[1] % 7 == 0
        print("Pauzner", c, "first label", rows[0][2], "return bits", out[1].bit_length())


def resets():
    count = 0
    for p in (3, 5, 7, 11, 13):
        for K in range(1, 16):
            for c in range(K+1, K+100):
                for k in range(1, K+1):
                    if k % p:
                        hits = [t for t in range(p) if not (c+t*k) % p]
                        assert len(hits) == 1
                        assert c+hits[0]*K < p*c
                        count += 1
    # The square fee really can clear 7, even with the next +1 row.
    rows, _ = trace(97, 581, 2)
    assert rows[0] == (97, 581, 7, 98, 49)
    assert rows[1][:4] == (2, 83, 43, 3)
    assert rows[1][1] % 7
    print("reset inequalities", count, "erasure", rows[0], "->", rows[1][:2])


# Truncated series in z=1/x_j. Test coefficients independently at a rational
# argument against finite tail sums/products and a finite error bound.
N = 8


def const(c):
    return [F(c)]+[F(0)]*(N-1)


def add(a, b):
    return [x+y for x, y in zip(a, b)]


def mul(a, b):
    return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(N)]


def inv(a):
    b = const(1/a[0])
    for i in range(1, N):
        b[i] = -sum(a[j]*b[i-j] for j in range(1, i+1))/a[0]
    assert mul(a, b) == const(1)
    return b


def series(rows):
    z = const(0)
    z[1] = F(1)
    one = const(1)
    C, U, S, J = one, one, const(0), const(0)
    v = [1, -2, 2, -2]
    real_c, real_u, real_s, real_j = F(1), F(1), F(0), F(0)
    for t, (a, b, n, d, g) in enumerate(rows[:4]):
        s = F(d, a)
        base = add(one, mul(const(s), z))
        rej = add(one, mul(const(s-2), z))
        C = mul(C, mul(rej, inv(base)))
        U = mul(U, add(one, mul(const(3), mul(z, z))))
        S = add(S, mul(z, inv(rej)))
        J = add(J, mul(const(v[t]), z))
        z = mul(mul(const(s), mul(z, z)), inv(base))
        assert not any(z[:min(N, 2**(t+1))])
        real_c *= F(n-2, n)
        real_u *= 1+3*F(a, b)**2
        real_s += F(1, n-2)
        real_j += v[t]*F(a, b)
    assert C[:3] == [1, -2, 0] and U[:3] == [1, 0, 3]
    assert S[:3] == [0, 1, 2]
    # A scalar auxiliary form in z and the tail (Y_limit - Y_prefix).
    # Nine columns and eight rows; recover a relation, not a zero column.
    cols = []
    for i in range(3):
        for k in range(3):
            col = const(1)
            for _ in range(k):
                col = mul(col, S)
            cols.append([F(0)]*i+col[:N-i])
    pivots = {}
    for j, col in enumerate(cols):
        u = [F(int(i == j)) for i in range(len(cols))]
        v = col[:]
        for k, (basis, coeff) in pivots.items():
            z0 = v[k]
            v = [x-z0*y for x,y in zip(v,basis)]
            u = [x-z0*y for x,y in zip(u,coeff)]
        if not any(v):
            assert u[j] and sum(bool(x) for x in u) > 1
            assert all(sum(x*c[k] for x,c in zip(u,cols)) == 0 for k in range(N))
            break
        k = next(i for i in range(N) if v[i])
        pivots[k] = [x/v[k] for x in v], [x/v[k] for x in u]
    else:
        raise AssertionError("auxiliary rank")
    r = F(rows[0][0], rows[0][1])
    assert r < F(1, 1000)
    for coeff, actual in zip((C, U, S, J), (real_c, real_u, real_s, real_j)):
        approx = sum(c*r**i for i, c in enumerate(coeff))
        assert abs(approx-actual) < 10**7*r**N


def coupled(rows, out):
    labels = [z[2] for z in rows]
    x = [F(b, a) for a, b, *_ in rows]+[F(out[1], out[0])]
    assert sum(F(1, n) for n in labels)+1/x[-1] == 1/x[0]
    # Arbitrary signed mask, including zeros.
    w = [(-1)**(i//2) if i % 2 == 0 else 0 for i in range(len(rows))]
    jumps = [b-a for a, b in zip([0]+w, w)]
    assert sum(F(c, n) for c, n in zip(w, labels)) == (
        sum(c/y for c, y in zip(jumps, x))-w[-1]/x[-1])
    P, G = 1, 1
    for i, (a, b, n, d, g) in enumerate(rows):
        P *= n
        G *= g
        assert P*rows[0][1] == G*(rows[i+1][1] if i+1 < len(rows) else out[1])
        for parity in (0, 1):
            sub = labels[parity:i+1:2]
            q = sum((F((-1)**j, v) for j, v in enumerate(sub)), F(0)).denominator
            loss = exact(prod(sub), q)
            assert G*G % loss == 0
    for j in range(len(rows)):
        a, b, n, d, g = rows[j]
        h, L = 2*a-d, 1
        for t in range(j, len(rows)):
            A, B, u, D, G = rows[t]
            h, L = h*(h+D*L), A*G*L*L
            y = rows[t+1][1] if t+1 < len(rows) else out[1]
            assert (L*y-h) % (a*(n-2)) == 0
            assert h % gcd(n-2, y) == 0
    return len(rows)


def escaped(heads, fees, target):
    found = []
    for j in range(len(heads)):
        y = F(2*heads[j]-fees[j]*heads[(j+1) % len(heads)])
        for i in range(j, j+2):
            a, g = heads[i % len(heads)], fees[i % len(heads)]
            d = g*heads[(i+1) % len(heads)]
            y = y*(y+d)/(a*g)
            if y.denominator != 1:
                break
        found.append(y)
    assert found == target
    print("comparison escape:", *found)


def controls():
    A = [8, 11, 16, 13, 16, 11, 8, 13]
    escaped(A, [1]*8, [F(260,11), F(75,4), F(2052,13), F(155,4),
                       F(2100,11), F(287,2), F(84,13), F(423,2)])
    escaped([26, 43], [1, 3], [F(576,43), F(16,3)])
    total = 0
    for a, b, k in [(11,893,6), (395,3719,12), (19636,373095,9),
                    (8,24292165005,8), (26,798826915100096307,8)]:
        rows, out = trace(a,b,k)
        total += coupled(rows, out)
        if b > 1000*a:
            series(rows)
        if a == 26:
            M = rows[0][2]**2+3
            for t, (A0, B, n, d, g) in enumerate(rows):
                assert (A0,d,g) == [(26,43,1),(43,78,3)][t%2]
                assert M == n*n+3
                M = exact(M*(B*B+3*A0*A0), d*d)
        if a == 8:
            assert [row[0] for row in rows] == A
            # R4-P error shape h=1: failure of both exact identities.
            fake = out[1]+b*b
            assert sum(F(1,row[2]) for row in rows)+F(8,fake) != F(8,b)
            h,L = 5,1
            for aa,bb,nn,dd,gg in rows:
                h,L = h*(h+dd*L),aa*gg*L*L
            assert (L*fake-h) % (b-5) != 0
    print("coupled rows",total,"series order",N-1)
    B = 9*5**100
    H = 3**10
    n = (B+43)*pow(26,-1,H) % H
    n += H*((1-n) % 2)
    n += 2*H*((1-n)*pow(2*H,-1,5) % 5)
    step = 10*H
    low = B//isqrt(isqrt(isqrt(isqrt(B))))
    n += step*((B+low-26*n+26*step-1)//(26*step))
    while gcd(n, B*559*3877) != 1:
        n += step
    delta = 26*n-B-43
    assert low <= delta+43 < 2*low and 0 < 9*delta < B-9
    assert F(26,B)-F(1,n)-F(43,B*n) == F(delta,B*n)
    assert (26*B*n-9*52) % (B-9) == 9*delta
    print("R4-P return error and R5-O progression separated")
    X, W, s, past = 4, 1, F(0), 1
    for j in range(9):
        n = X+3
        assert gcd(W, n-2) == 1
        assert lcm(W,n-2) == W*(n-2)
        past_loss = prod(gcd(n-2, 4**(2**i)+3) for i in range(j))
        assert past_loss % gcd(n-2, past) == 0
        past *= n
        for t in range(20):
            assert gcd(n-2, pow(X, 2**t, n-2)+3) == 1
        s += F(1,n-2)+F(1,n-4)
        X, W = X*X, W*(n-2)
        assert s+F(2,X-1) == F(2,3)
    print("lcm-only model", W.bit_length(), "bits")


if __name__ == "__main__":
    pauzner()
    resets()
    controls()
    print("[EXACT COMPUTATION] PASS")
