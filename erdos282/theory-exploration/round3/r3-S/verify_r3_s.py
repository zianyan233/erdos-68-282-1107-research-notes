# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""[EXACT COMPUTATION] Finite replays for R3-S; no external inputs."""
from fractions import Fraction as F
from math import gcd, isqrt, lcm, prod

if not __debug__:
    raise RuntimeError("assertions required")


def tails(xs):
    s, out = F(0), []
    for x in reversed(xs):
        s += F(1, x*x)
        out.append(s)
    return out[::-1]


def greedy(xs, rs):
    return (all(x < y for x, y in zip(xs, xs[1:])) and
            all(x >= 2 and 1 <= r*x*x and r*(x-1)**2 < 1
                for x, r in zip(xs, rs)))


def integral(t):
    assert t.denominator == 1
    return t.numerator


def merge(left, right):
    r, d = left
    s, e = right
    g = gcd(d, e)
    if (s-r) % g:
        return None
    k = ((s-r)//g * pow(d//g, -1, e//g)) % (e//g)
    return ((r + k*d) % lcm(d, e), lcm(d, e))


def lock(h, j):
    # h * a^2 + j
    d = h.denominator
    if d % j.denominator:
        return None
    return ((-integral(d*j)*pow(h.numerator, -1, d)) % d, d)


def fold(rows):
    state = (0, 1)
    for row in rows:
        if row is None:
            return None
        state = merge(state, row)
        if state is None:
            return None
    return state


def coupled(xs, aa, mm):
    bs = []
    for i, x in enumerate(xs[:-1]):
        m, n = mm[i:i+2]
        f = gcd(m, n)
        u, v = m//f, n//f
        d = x//(u*v)
        assert d > 0 and x == d*u*v and f % d == 0
        e = f//d
        assert gcd(e, u*v) == gcd(aa[i+1], v) == 1
        assert aa[i]*v*v == e*e + aa[i+1]*u*u
        b = d*u*u
        assert m*x == n*b and aa[i]*x*x-m*m == b*b*aa[i+1]
        bs.append(b)
    for i, (b, c) in enumerate(zip(bs, bs[1:])):
        x, y = xs[i:i+2]
        a, h, j = aa[i:i+3]
        assert a*x**4 - b*b*h*(x*x+y*y) + (b*c)**2*j == 0
        if b == c == 1:
            assert a*x**4 - h*(x*x+y*y) + j == 0
    return bs


def word(xs, ms=None):
    rs = tails(xs)
    assert greedy(xs, rs)
    if ms is not None:
        assert len(ms) == len(xs) and ms[-1] == xs[-1]
        aa = [integral(m*m*r) for m, r in zip(ms, rs)]
        # Sufficient minimality for these particular controls.
        assert all(gcd(a, m) == 1 for a, m in zip(aa, ms))
        coupled(xs, aa, ms)
        L = lcm(*xs[:-1])
        T = gcd(xs[-1], L)
        a = xs[-1]//T
        assert gcd(a, L//T) == 1
        rows = []
        for m, r in zip(ms, rs):
            assert m % a == 0
            c = m//a
            assert L % c == 0
            h, j = c*c*(r-rs[-1]), F(c*c, T*T)
            assert h.denominator == j.denominator == (T//gcd(T, c))**2
            rows.append(lock(h, j))
        residue, modulus = fold(rows)
        assert modulus == (xs[-1]//gcd(*ms))**2
        assert gcd(a, modulus) == 1 and a*a % modulus == residue
    return rs


def interior():
    b, t = 113, 1282
    xs = [65, 5*b, 65*t]
    ms = [5*b*t, 13*b*t, 65*t]
    word(xs, ms)
    assert gcd(ms[0], ms[-1]) == 5*t and gcd(*ms) == t
    E = 65
    rows = []
    for p, i in [(5, 1), (13, 0)]:
        H = E*E*tails(xs[:-1])[i]
        assert gcd(p, H.denominator*H.numerator) == 1
        rows.append((-H.denominator*pow(H.numerator, -1, p*p) % (p*p), p*p))
    assert fold(rows) == (t*t % (E*E), E*E)
    print("[EXACT COMPUTATION] prime marks: endpoint modulus 169; all cuts 4225")


def families():
    t, u = 5, 1
    for i in range(1, 30):
        assert t*t+1 == 26*u*u
        d = 4*t*t+3
        z = t*d
        ell = 4*z*z+3
        b, g = z*ell, 2*u*(4*t*t+1)*(4*z*z+1)
        p = (36*t*t+1)*ell*ell+234
        r = word([d, 6*z, g, g*b])
        assert r[2] == F(13, 2*b*b) and r[0] == F(p, 36*b*b)
        assert (p-81*d) % (d*d) == 0 and gcd(p, d*d) == d
        if i == 1:
            assert r[0].denominator == 104335256760414300
        if i == 29:
            assert d % 361 == 0 and gcd(p, 36*b*b) == d
            integral(r[0]*(6*b//19)**2)
        t, u = 51*t+260*u, 10*t+51*u
    for s in range(1, 501):
        v, f = 16*s**4+12*s*s+1, 16*s**4+20*s*s+5
        b = s*f
        assert b*b+1 == (s*s+1)*v*v
        h = 3*s*b
        r = word([v, h, b*v], [h, h*v, b*v])
        assert r[0]*h*h == 9*s**4+9*s*s+1
    assert [x for x in range(59) if (36*x+29) % 59 == 0] == [50]
    assert pow(50, 29, 59) == 58
    for t in (31, 32, 33):
        word([5, 35, 7*t], [7*t, 35*t, 7*t])
    for factor, b, g, h, j in [(2, 1, 1, 3, 2), (26, 5, 1, 51, 10)]:
        for _ in range(24):
            b, g = h*b+factor*j*g, j*b+h*g
            assert b*b+1 == factor*g*g
            if g < 20:
                continue
            ms = [40*b, 8*b, b, g*b] if factor == 2 else None
            r = word([5, 8, g, g*b], ms)
            assert r[2] == F(factor, b*b)
            assert r[0] == F(89, 1600) + F(factor, b*b)
    t, u = 5, 1
    for _ in range(3):
        for k in range(6):
            z, v, roots = t, u, []
            for i in range(k):
                d = 4*z*z+3
                roots.append(3**(k-1-i)*d)
                z, v = z*d, v*(4*z*z+1)
            b, g = z*(4*z*z+3), 2*v*(4*z*z+1)
            rs = word(roots+[6*z, g, g*b])
            assert 2*(b*b+1) == 13*g*g
            p = integral(36*9**k*b*b*rs[0])
            assert gcd(p, (z//t)**2) == z//t
        t, u = 51*t+260*u, 10*t+51*u
    for length in range(3, 9):
        pre = [5]
        while len(pre) < length-1:
            pre.append(pre[-1]**2)
        f = pre[-1]
        for j in range(8):
            q = f+25*j+7
            n = f*q
            p = integral(n*n*word(pre+[n])[0])
            assert q % 25 == 7 and gcd(p, q) == 1 and p % 25 == 0
            assert (n//5)**2*F(p, n*n) == p//25
    xs = [5, 25, 625, 4375]
    assert not greedy(xs, tails(xs))
    print("[EXACT COMPUTATION] twice-cubic 29; quintic 500; cross-prime 3;"
          " Pell 47; ladders 18; dense 48 + rejection")


def minus_one(p):
    assert p % 4 == 1 and all(p % j for j in range(2, isqrt(p)+1))
    r = next(pow(j, (p-1)//4, p) for j in range(2, p)
             if pow(j, (p-1)//2, p) == p-1)
    return lift(r, p, p*p)


def lift(r, base, modulus):
    d = base
    assert (r*r+1) % d == 0
    while d < modulus:
        d *= base
        r = (r-(r*r+1)*pow(2*r, -1, d)) % d
        assert (r*r+1) % d == 0
    assert d == modulus
    return r


def shadows():
    for d, p, q in [(7, 881, 6497441), (8, 449, 3824669), (11, 241, 1867769)]:
        m = 10
        assert (p*p-1) % (m*d*d) == (q*q+d*d) % (p*p) == 0
        r = minus_one(q)
        a, step = merge((p*r % (q*q), q*q), (3, m))
        for j in range(1, 5):
            u = a+step*j
            assert (u*u+p*p) % (q*q) == 0
            x = word([3, d])
            y = word([3, d*p, p*q, q*u])
            diff = x[0]-y[0]
            v = integral(u*u*diff)
            assert diff == x[1]-y[1] and v > 0 and v % m == 0
            assert gcd(v, u) == 1 and gcd(u, m) == 1
    print("[EXACT COMPUTATION] 12 moving-seed shadows, modulus 10")


def skeleton(k):
    # Small exact arithmetic controls, not claims of scaled log heights.
    pre = [17, 89, 1009, 65537][:k-1] + [5*13**8]
    K, U = 5, prod(pre)//5
    W = 29**16
    step = 2*13*29*17*89*1009*65537
    m = step*(10**24+1)
    while ((m*m+1)**2 + (pre[-1]//K)**2) % (K*K):
        m += step
    V = m*m+1
    T = U*W*V
    fixed = pre+[W, K*V]
    cs = [prod(pre[:i]) for i in range(k+1)] + [U*K*W, T]
    fs = tails(fixed)+[F(0)]
    rows = [lock(c*c*f, F(c*c, T*T)) for c, f in zip(cs, fs)]
    residue, mod = fold(rows)
    assert mod == T*T and gcd(residue, T) == 1
    for i in range(1, len(rows)):
        assert merge(fold(rows[:i]), fold(rows[i:])) == (residue, mod)
    pieces = [(p, minus_one(p) % p) for p in pre[:-1]]
    pieces += [(13**8, lift(minus_one(13) % 13, 13, 13**8)),
               (W, lift(minus_one(29) % 29, 29, W)), (V, m)]
    sol = (0, 1)
    for (v, root), x in zip(pieces, fixed):
        j = lift(root, v, v*v)
        b = j*(x//v)*pow(T//v, -1, v*v) % (v*v)
        sol = merge(sol, (b, v*v))
    a, modulus = sol
    assert modulus == mod and a*a % mod == residue
    assert not any(j*j % mod == residue for j in range(1, 101))
    a += mod
    if a % 5 == 0:
        a += mod
    assert gcd(a, 5*T) == 1
    xs = fixed+[a*T]
    word(xs, [a*c for c in cs])
    for mask in range(1, 1 << len(pieces)):
        inds = [i for i in range(len(pieces)) if mask >> i & 1]
        E = prod(pieces[i][0] for i in inds)
        H = sum((F(E*E, fixed[i]**2) for i in inds), F(0))
        z = xs[-1]//E
        assert gcd(H.denominator, E) == gcd(H.numerator, E) == 1
        assert (H.numerator*z*z+H.denominator) % (E*E) == 0
    return len(rows)


def exact_lengths(R):
    # [EXACT COMPUTATION] Arithmetic segments, not greedy words.
    xs = []
    p = 3
    while len(xs) < R-1:
        if all(p % j for j in range(2, isqrt(p)+1)):
            xs.append(p)
        p += 2
    ms, aa = [2], [3]
    for x in xs:
        aa.append(aa[-1]*x*x-ms[-1]**2)
        ms.append(ms[-1]*x)
        assert aa[-1] > 0 and gcd(aa[-1], ms[-1]) == 1
    assert coupled(xs+[1], aa, ms) == [1]*(R-1)
    # [EXACT COMPUTATION] Sparse polynomials in B for genuine greedy x_i=B^(2^i), B>=5.
    powers = [1 << i for i in range(R)]
    A = [{2*(powers[-1]-h): 1 for h in powers[i:]} for i in range(R)]
    for i, (x, y) in enumerate(zip(powers, powers[1:])):
        assert A[i] == {**A[i+1], 2*(powers[-1]-x): 1}
        if i+2 == R:
            break
        coeff = {}
        for poly, shift, sign in [(A[i], 4*x, 1), (A[i+1], 4*x, -1),
                                  (A[i+1], 2*x+2*y, -1),
                                  (A[i+2], 2*x+2*y, 1)]:
            for e, c in poly.items():
                coeff[e+shift] = coeff.get(e+shift, 0)+sign*c
        assert not any(coeff.values())


def ray(R, s):
    k = R-3
    B, n, w, y, c, z = 57347611, 166029510, 45480882, 65711170, 2510153, 54837458
    theta = F(B, n)
    assert B == c+z and n == w+y+z
    assert 3*w == 2*(c+y) and 4*w > 3*B and 3*(c+y) < 2*n
    assert min(2*(B-w)+2*(w+z-y), c+2*(w+z-y)) >= B
    h = s+(1-s)*2**k
    W, V, K, end = (h*j/B for j in (w, y, c, n))
    ms, xx, ss, qq = [F(1)], [], [], []
    for _ in range(k):
        x = ms[-1]-s
        xx.append(x)
        ss.append(s)
        qq.append(0)
        ms.append(ms[-1]+x)
    assert ms[-1] == h
    xx += [W, K+V, end]
    ms += [h+W, end]
    ss += [h-W, h+W-K-V, F(0)]
    qq += [0, K]
    assert ms == [x+s for x, s in zip(xx, ss)]
    for i in range(R-1):
        assert 3*xx[i] <= 2*xx[i+1]
        assert ms[i+1] == ms[i]+xx[i]-2*qq[i]
        assert ss[i+1]+2*qq[i] <= ms[i]
        assert sum(qq[:i+1])+2*(ss[i]+ss[i+1]) >= 1
    assert 1/end == theta/h < 3*F(2, 3)**R
    if s == F(1, 2):
        assert 1/end == 2*theta/(2**k+1)
    a = F(1) if k else 1-K
    U = h-1-K if k else F(0)
    T = U+W+V
    assert T+a == end and 2*T > a and sum(xx[:-1]) >= 1
    if k:
        assert K < xx[k-1] and V/2 > 2*K
        assert (V+W)/2-2*K > 1 and a+V < 2*(U+W)
    # [EXACT COMPUTATION] Terminal cases and global subset envelope.
    assert min(end, W+max(0, end-3*W), K+V) > h
    if k:
        assert end/3 > 1
    assert (end/3 > 1) == (k >= 1)
    for i in range(len(xx)-1):
        assert sum(xx[i:-1]) >= (h if i >= k else 1)
    assert end/2 > h >= 1
    for b in [F(0), end/3, end/2, end, sum(xx[:-1])]:
        assert b+max(0, end-3*b) >= end/3
        assert b+max(0, end-2*b) >= end/2


def main():
    interior()
    families()
    shadows()
    for k in range(1, 5):
        assert skeleton(k) == k+3
    assert fold([(1, 4), (2, 6)]) is None
    assert lock(F(1, 2), F(1, 3)) is None
    assert fold([(1, 4), (5, 6)]) == (5, 12)
    print("[EXACT COMPUTATION] 4 CRT skeletons: all joins, all nonempty masks,"
          " no a<=100, genuine larger lifts")
    for R in range(3, 41):
        exact_lengths(R)
        for s in (F(1, 2), F(17, 32)):
            ray(R, s)
    print("[EXACT COMPUTATION] R=3..40: clean integer segments, symbolic greedy"
          " words, rational lift and price inequalities: PASS")


if __name__ == '__main__':
    main()
