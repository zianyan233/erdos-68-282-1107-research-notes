# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""[EXACT COMPUTATION] Finite tests only; scopes and derivations in report.md."""
from collections import Counter
from fractions import Fraction as Fr
from itertools import combinations, product
from math import gcd, isqrt, prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

A = (8, 11, 16, 13, 16, 11, 8, 13)
P = 2**10 * 11**2 * 13**2
PR = (2, 11, 13)


def local_ok(x, p, m, rows):
    """[EXACT COMPUTATION] (a) Propagate a congruence with quadratic gain."""
    for j in range(rows):
        a, c = A[j % 8], A[(j + 1) % 8]
        if (2*a) % p == 0 and x % p == 0:
            return False
        d = 1
        while (a // d) % p == 0:
            d *= p
        need = d * (2 if p == 2 else 1)
        assert m % need == 0
        if (x + c - a) % need:
            return False
        m = m * gcd(m, 2*x + c) // d
        assert m > 0
        x = x*(x+c)//d * pow(a//d, -1, m) % m
        if (2*c) % p == 0:
            assert m % p == 0
            if x % p == 0:
                return False
    return True


def trees(n):
    """[EXACT COMPUTATION] (a) Extend only complete tested prefixes."""
    out = []
    for p in PR:
        if p == 2:
            schedule = [(16, 1)] + [(2**(3,3,2,2)[j % 4], 3+2*j)
                                    for j in range(4*n-1)]
        else:
            schedule = [(p, j+1) for j in range(8*n) if A[j % 8] % p == 0]
        m, xs = 1, [0]
        for step, rows in schedule:
            xs = [x+m*j for x in xs for j in range(step)
                  if local_ok(x+m*j, p, m*step, rows)]
            m *= step
        assert all(local_ok(x, p, m, 8*n) for x in xs)
        out.append((m, sorted(xs)))
    assert [m for m, _ in out] == [4*1024**n, 121**n, 169**n]
    assert [len(xs) for _, xs in out] == [16**n//2, 8**n//2, 4**n]
    return out


def crt(t):
    q = prod(m for m, _ in t)
    parts = []
    for m, xs in t:
        u = (q//m) * pow(q//m, -1, m)
        parts.append([u*x % q for x in xs])
    return q, parts, sorted(sum(v) % q for v in product(*parts))


def advance(x, steps):
    """[EXACT COMPUTATION] (a) Signed formal rows, not negative greedy starts."""
    for j in range(steps):
        a, c = A[j % 8], A[(j+1) % 8]
        d, r = divmod(x+c, a)
        assert r == 0 and d % 2 and gcd(x, 2*a) == 1
        x *= d
        assert gcd(x, 2*c) == 1
    return x


def kernel(z, b, l):
    if z == 1:
        return 1
    g = (1-pow(z, b, l))*pow(1-z, -1, l) % l
    return g*g * pow(z, 1-b, l) * pow(b*b, -1, l) % l


def packet(q, parts, xs):
    """[EXACT COMPUTATION] (a) Root-of-unity identity in a prime field."""
    l, w = 1088868353, 1083142133
    assert all(l % d for d in range(2, isqrt(l)+1))
    assert pow(w, q, l) == 1 and all(pow(w, q//p, l) != 1 for p in PR)
    interval = range(17, 41)
    b = q//(8*len(interval)**2)
    divs = (1024, 121, 169)
    assert b > max(divs) and 4*b*len(interval) < q
    spec = [0, 0]
    for h in range(1-b, b):
        z = pow(w, h, l)
        d = sum(pow(z, -x, l) for x in interval) % l
        s = prod(sum(pow(z, r, l) for r in part) % l for part in parts)
        term = (b-abs(h))*s*d
        spec[0] += term
        if all(h % v for v in divs):
            spec[1] += term
    spec = [v*pow(b*b*len(interval), -1, l) % l for v in spec]
    # For subgroup multiples of v, b need not be divisible by v.
    # b-v|j| is a linear combination of two consecutive triangular weights.
    space = [0, 0]
    for k in range(4):
        for subset in combinations(divs, k):
            v = prod(subset)
            a, r = divmod(b, v)
            total = 0
            for y in xs:
                for x in interval:
                    z = pow(w, v*(y-x), l)
                    total += ((v-r)*a*a*kernel(z, a, l) if a else 0)
                    if r:
                        total += r*(a+1)**2*kernel(z, a+1, l)
            if not k:
                space[0] = total
            space[1] += (-1)**k * total
    space = [v*pow(b*b*len(interval), -1, l) % l for v in space]
    assert spec == space and spec[0] != spec[1] and spec[1]
    print("packet B, field, full/high:", b, l, *spec)


def diagonal():
    """[EXACT COMPUTATION] (a) Local fibers and signed injection."""
    prev = None
    for n in (1, 2, 3):
        t = trees(n)
        if prev:
            for (m, ys), (_, xs), s in zip(prev, t, (16, 8, 4)):
                assert Counter(x % m for x in xs) == Counter({y:s for y in ys})
        prev = t
        print("depth, local counts:", n, *(len(xs) for _, xs in t))
        if n == 3:
            continue
        q, parts, xs = crt(t)
        assert q == 4*P**n and len(set(xs)) == len(xs) == 512**n//4
        signed = [x if 2*x <= q else x-q for x in xs]
        assert min(xs) == (121229, 24292165005)[n-1]
        assert all(x < -18 or x > 16 for x in signed)
        print("  first positive / nearest negative:", min(xs), max(x for x in signed if x < 0))
        if n == 1:
            q1, s1 = q, set(xs)
            packet(q, parts, xs)
        else:
            first = {advance(x, 1) for x in signed}
            assert len(first) == len(xs) and min(first) > 16
            for x in sorted(signed, key=abs)[:32]:
                y = advance(x, 8)
                assert y % q1 in s1 and y > 16
            newton(xs[0], A, (1,)*8, 12)
    assert 11**2 * 13**2 * 2**10 == P
    assert 512*40898 == P
    assert max(Fr(16,1024), Fr(8,121), Fr(4,169)) == Fr(8,121)
    assert 3**2 * 8 < 121


def newton(b, word, gs, steps):
    """[EXACT COMPUTATION] (a,c) Check rational moments on actual finite prefixes."""
    a0, x, gprod, t, recip = word[0], b, 1, [1], Fr(0)
    for i in range(steps+1):
        a = word[i % len(word)]
        u = gprod*a
        val = sum(Fr((-1)**j*(a0+b*j), 2**j)*v for j,v in enumerate(t))
        assert val == Fr(u, 2**i)
        assert Fr(a0,b)-recip == Fr(a,x)
        if i == steps:
            print("Newton rows, seed, scaled last moment:", steps, b, u)
            return
        g, c = gs[i % len(gs)], word[(i+1) % len(word)]
        d = (x+g*c)//a
        assert a*d == x+g*c and d % 2 and 0 < g*c < 2*a
        assert gcd(x,2*a) == 1 and gcd(x*d,g*c) == g
        assert gprod*g*c < 2*u
        recip += Fr(1,d)
        x, gprod = x*d//g, gprod*g
        k = (d+1)//2
        t = [k*v+w for v,w in zip(t+[0], [0]+t)]


def fifth():
    for b in range(131, 1000000, 4):
        if (b+43) % 26 or gcd(b,26) != 1:
            continue
        y = b*((b+43)//26)
        if (y+78) % 43 or gcd(y,43) != 1:
            continue
        d = (y+78)//43
        if gcd(y*d,78) == 3:
            newton(b, (26,43), (1,3), 2)
            return
    raise AssertionError("no test seed")


def branch(y, s, bit, prec):
    """[EXACT COMPUTATION] (d,e) Lift t(t-1)=3y with t=bit mod 3."""
    t, m = bit, 3
    for _ in range(prec):
        v = (3*y-t*(t-1))//m * pow(2*t-1, -1, 3) % 3
        t += v*m
        m *= 3
    assert (t*(t-1)-3*y) % m == 0
    return s*t, 2*t-1


def sparse():
    """[EXACT COMPUTATION] (d,e) Unequal gaps, unit and nonunit coefficients."""
    for gap in (2, 5, 9):
        types = [1] + [1 if j % 2 else 3 for j in range(gap)]
        widths = [1 if s == 1 else 2 for s in types]
        tail, r = sum(widths[1:]), 6
        m = 3**r
        hist = Counter()
        for bits in product((0,1), repeat=len(types)):
            y, slope = 0, 1
            for s, bit in zip(types[:0:-1], bits[:0:-1]):
                y, den = branch(y, s, bit, r)
                slope = slope*pow(den, -1, m) % m
            _, den = branch(y, 1, bits[0], r)
            v = ((1+pow(den,-1,m))*slope + 9) % m
            k = 0
            while k < r and v % 3 == 0:
                k += 1
                v //= 3
            hist[k] += 1
        assert sum(hist.values()) == 2**(gap+1) and hist[0] == 2**gap
        print("derivative gap / precision / valuations:", gap, tail, sorted(hist.items()))
    # f=z(z-1)/3, zero branch: b/3+y=b^2/3 exactly.
    for gap in (1, 3, 6, 9):
        prec = 2*gap+5
        for u in (1,2,4,8):
            y = u
            for _ in range(gap):
                y, _ = branch(y, 1, 0, prec)
            z, _ = branch(y, 1, 0, prec)
            assert y % 3**gap == 0 and y % 3**(gap+1)
            v = (3*y+z)//3**(gap+1) + 3**(gap+2)*u
            assert v % 3**(gap+1) == 0 and v % 3**(gap+2)
    print("flat all-zero prefixes checked through gap 9")


if __name__ == "__main__":
    diagonal()
    fifth()
    sparse()
    print("[EXACT COMPUTATION] PASS (finite identities only)")
