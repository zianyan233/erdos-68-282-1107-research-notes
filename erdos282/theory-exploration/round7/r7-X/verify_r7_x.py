# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Finite checks of the R7-X identities. No project data or third-party modules."""
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, gcd, isqrt, lcm, prod


def digit(r, last=0):
    assert r > 0
    return max(last + 1, 1 + isqrt((r.denominator - 1) // r.numerator))


def delta(n):
    return F(1, (n - 1)**2) - F(1, n*n)


@lru_cache(None)
def factors(z):
    assert z > 0
    p = 2
    out = {}
    while p*p <= z:
        while z % p == 0:
            z //= p
            out[p] = out.get(p, 0) + 1
        p += 1
    if z > 1:
        out[z] = 1
    return out


def support(*zs):
    return set().union(*(factors(z) for z in zs))


def rad(z):
    return prod(factors(z))


def supported(z, primes):
    # Avoid trial division of a product when its possible support is known.
    out = {}
    for p in primes:
        while z % p == 0:
            out[p] = out.get(p, 0)+1
            z //= p
    assert z == 1
    return out


def odd(z, primes):
    return {p for p, v in supported(z, primes).items() if v % 2}


def path(x, count):
    states, roots = [x], []
    for _ in range(count):
        if not states[-1]:
            break
        n = digit(states[-1], roots[-1] if roots else 0)
        roots.append(n)
        states.append(states[-1] - F(1, n*n))
    return roots, states


def ledger(ns, rs):
    # Every prefix on the same scale. Last remainder may vanish.
    assert len(rs) == len(ns) + 1
    b0 = rs[0].denominator
    b, D, P, G = b0, b0, 1, 1
    common = gcd(*(r.denominator for r in rs))
    assert gcd(*(r.denominator//common for r in rs)) == 1
    for j, n in enumerate(ns):
        a, a1, b1 = rs[j].numerator, rs[j+1].numerator, rs[j+1].denominator
        E = a*n*n - b
        c = gcd(E, b*n*n)
        assert (E, b*n*n) == (c*a1, c*b1)
        assert n == digit(rs[j], ns[j-1] if j else 0)
        G *= c
        P *= n
        D = lcm(D, n*n)
        assert D % b1 == 0 and G*b1 == b0*P*P
        assert G == (b0*P*P//D)*(D//b1)
        assert (D//b1)*a1 == (D//b0)*rs[0].numerator - sum(
            D//(k*k) for k in ns[:j+1])
        assert gcd(D//b0*rs[0].numerator, *(D//(k*k) for k in ns[:j+1])) == 1
        w = gcd(b, n*n)
        x, y = b//w, n*n//w
        assert gcd(x, y) == gcd(a*y-x, x*y) == 1
        v = gcd(a*y-x, w)
        assert c == w*v and v*a1 == a*y-x and b1*v == b*y
        assert (v*a1+x) % y == (v*a1-a*y) % x == 0
        assert b1*a*n*n - b*a1*n*n == b*b1
        assert b1*(b//common) == b*(b1//common)
        if gcd(n, b) == 1:
            assert (a1+b) % (n*n) == 0 and (a1-a*n*n) % b == 0
        if rs[j] < F(1, (n-1)**2):
            assert 0 <= rs[j+1] < delta(n)
        if rs[j+1]:
            assert F(b1, gcd(b1, n*n)) >= F(a1, 1)/(rs[j+1]*n*n)
        b = b1


def small_ledgers():
    tests = births = losses = 0
    for b in range(2, 151):
        for a in range(1, b):
            if gcd(a, b) > 1:
                continue
            ns, rs = path(F(a, b), 3)
            if ns[0] < 4:
                continue
            ledger(ns, rs)
            D, P, born, changes = b, 1, 0, 0
            for i, n in enumerate(ns):
                t = rs[i+1]
                if not t:
                    break
                A, B, old = t.numerator, t.denominator, rs[i].denominator
                g = old*n*n//B
                ps = support(b, *ns[:i+1])
                assert odd(g, ps) == odd(old, ps) ^ odd(B, ps)
                J = odd(B, ps) - odd(old, ps)
                for p in J:
                    assert supported(old, ps)[p] == 2*factors(n)[p]
                    assert g % (p**3) == 0
                born += len(J)
                births += len(J)
                changes += len(odd(g, ps))
                assert changes == len(odd(b, ps))-len(odd(B, ps))+2*born
                D, P = lcm(D, n*n), P*n
                assert odd(D//B, ps) == odd(D, ps) ^ odd(B, ps)
                assert odd(D, ps) <= odd(b, ps)
                assert not (odd(B, ps)-odd(b, ps))-odd(D//B, ps)
                losses += int(D > B)
                z = [D//(m*m) for m in ns[:i+1]] + [D//B*A, D//b*a]
                assert sum(z[:-1]) == z[-1] and gcd(*z) == 1
                union = ps | support(a, A)
                R = prod(union)
                for v in z:
                    supported(v, union)
                C, rem = divmod(rad(b)*P*rad(a)*rad(A), R)
                assert not rem
                assert F(max(z), R) == (F(D//B, b*rad(b)*P)/t
                                        * (a//rad(a))*(A//rad(A))*C)
                ratio = t*n*n
                assert ratio.denominator == B//gcd(B, n*n)
                assert ratio.numerator >= A and ratio < 1
                assert ratio.denominator == ratio.numerator/ratio
                tests += 1
    assert births and losses
    for x in (F(1, 2), F(1, 3), F(1, 35), F(1, 92)):
        ns, rs = path(x, 15)
        ledger(ns, rs)
    assert path(F(1, 2), 6)[0] == [2, 3, 4, 5, 6, 11]
    assert path(F(1, 92), 1)[1][1] == F(1, 1150)
    # The formal residual with the exact denominator can miss the real cap.
    r = F(1, 16)-F(1, 25)
    assert r == F(9, 400) and r == delta(5)
    assert digit(F(1, 16)) == 4
    # p=5 is fresh in both hypothetical subtractions, with different seeds.
    assert (9+16) % 25 == (59+16) % 25 == 0
    assert F(3, 16)-F(1, 25) == F(59, 400)
    print("prefix height identities:", tests, "births:", births, "lost-layer cuts:", losses)


def shadows():
    primes = [p for p in range(3, 5000) if factors(p) == {p: 1}]
    fresh = primes[:14]
    packages = [primes[0]]
    j = 1
    for N in (1, 2, 4, 8):
        bases = []
        for _ in range(3):
            bases.append(prod(primes[j:j+N]))
            j += N
        packages.extend(bases[i % 3] for i in range(N))
    for name, bases in (("fresh", fresh), ("packages", packages[:14])):
        ns = []
        for p in bases:
            target = 2**64 if not ns else 4*(isqrt(ns[-1]**3)+1)
            lo, hi = 0, target.bit_length()
            while hi-lo > 1:
                m = (lo+hi)//2
                if p**m < target:
                    lo = m
                else:
                    hi = m
            n = p**hi
            assert n//p < target <= n
            ns.append(n)
        counts = 0
        for t in range(2, len(ns)):
            w = ns[t]**2
            B = 4
            while B <= 2*w:
                B *= 4
            assert 2*w < B <= 8*w
            S = sum((F(1, n*n) for n in ns[:t]), F(0))
            a = ceil(B*(S + F(1, w)))
            a += 1-a % 2
            x = F(a, B)
            roots, rs = path(x, t)
            assert roots == ns[:t] and rs[0].denominator == B
            ledger(roots, rs)
            L = 1
            for i in range(t):
                assert F(1, ns[i+1]**2) <= rs[i+1] < F(2, ns[i+1]**2)
                L = lcm(L, ns[i])
                assert rs[i+1].denominator == B*L**2
                assert rs[i+1] < delta(ns[i])
            assert x-F(1, ns[0]**2) < F(2, ns[1]**2)
            counts += 1
        print(name, "exact dyadic shadows:", counts, "longest:", len(ns)-1)


def norm_lock(a, b):
    n = digit(F(a*a, b*b))
    d = a*n-b
    assert 0 < d < a and n >= 4 and gcd(a, b) == 1
    E = d*(2*a*n-d)
    v = isqrt(E)
    assert v*v == E
    c = gcd(v, b*n)
    A, B = v//c, b*n//c
    assert gcd(A, B) == 1 and A > 1
    assert F(a*a, b*b)-F(1, n*n) == F(A*A, B*B)
    m = digit(F(A*A, B*B))
    D = A*m-B
    assert 0 < D < A
    g = gcd(n, b)
    assert g == gcd(n, d) and c % g == 0 and g*g % c == 0
    u, h = c//g, d//g
    H = 1 if h % 2 else 2
    x, y = isqrt(h//H), isqrt((2*a*(n//g)-h)//H)
    assert a % 2 == 1 and gcd(x, y) == gcd(a, x) == 1
    assert d == g*H*x*x and 2*a*n-d == g*H*y*y and u*A == H*x*y
    assert 4*a*u*B == g*H*H*(y**4-x**4)
    K, rem = divmod(4*a*u*D-g*H*H*x**4, y)
    assert not rem
    L, rem = divmod(K*K+g*g*H**4*x**6, a)
    assert L > 0 and not rem
    assert abs(K) <= H*x*max(d, F(4*a*D, A))
    assert g*L*a <= 2*H*d*max(d, F(4*a*D, A))**2
    assert L % (2*H**3) == 0
    e, ep = F(d, a), F(D, A)
    assert F(a*a, g)*e*(e*e+(4*ep-e*F(x, y))**2) == F(L, H)
    if A % 2 == 0:
        assert H == 2
    return n, m, g, u, H, x, y, K, L


def square_scan():
    total = 0
    types = set()
    for n in range(4, 150):
        for a in range(2, 200):
            for d in range(1, a):
                if gcd(a, d) > 1:
                    continue
                E = d*(2*a*n-d)
                v = isqrt(E)
                if v*v == E and v > gcd(v, (a*n-d)*n):
                    data = norm_lock(a, a*n-d)
                    assert data[0] == n
                    _, _, g, u, H = data[:5]
                    types.add((H, g > 1, u > 1))
                    total += 1
    assert len(types) == 6
    print("square locks:", total, "parity and cancellation types:", len(types))


def sharp(H):
    count = 0
    for t in range(7, 200, 4):
        k, x = t**3, 2*t*(t**8//2048)+H
        a = H*(k*k+x**6)//2
        f, M = 4*a//(H*H), H*x
        assert f*H*H == 4*a
        z0 = x**4*pow(f, -1, k) % k
        z1 = (x**4-t*k)*pow(f, -1, M) % M
        z = z0+k*((z1-z0)*pow(k, -1, M) % M)
        D = H*k*x**3//16
        D += (z-D) % (k*M)
        y, w = divmod(f*D-x**4, k)
        assert not w and (y+t) % M == 0
        n, w = divmod(H*(x*x+y*y), 2*a)
        assert not w
        b = a*n-H*x*x
        A, B = H*x*y, b*n
        assert gcd(A, B) == 1 and gcd(a, b) == 1 and A % 2 == H % 2
        m, w = divmod(B+D, A)
        assert not w and 0 < D < A
        assert norm_lock(a, b) == (n, m, 1, 1, H, x, y, H*H*k, 2*H**3)
        ns, rs = path(F(a*a, b*b), 3)
        ledger(ns, rs)
        assert ns[:2] == [n, m] and rs[1] == F(A*A, B*B) and rs[2] > 0
        for q in (F(m**3, n**5), F(ns[2]**3, m**5), F(a*a, 16*H*H*n)):
            assert F(99, 100) < q < F(101, 100)
        count += 1
    print("sharp constant", 16*H*H, ":", count, "exact two-jump checks")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    small_ledgers()
    shadows()
    square_scan()
    sharp(1)
    sharp(2)
