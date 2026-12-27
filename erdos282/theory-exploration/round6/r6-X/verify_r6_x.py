# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Finite checks only. Run with assertions, from the lab root."""
from fractions import Fraction as F
from itertools import permutations, product
from math import gcd, isqrt, prod


def digit(r, last=0):
    assert r > 0
    return max(last + 1, 1 + isqrt((r.denominator - 1) // r.numerator))


def delta(n):
    return F(1, (n-1)**2) - F(1, n*n)


def margins():
    q = F(2, 3)
    c = {m: (1-2*q**m)/(2*m) for m in range(1, 20)}
    assert max(c, key=c.get) == 4 and c[4] == F(49, 648) > F(1, 14)
    assert all(2*q**m + 2*m*c[4] >= 1 for m in c)
    # Geometric price, discriminating the two asymmetric errors.
    for m in range(1, 10):
        for x, w in product(range(7), repeat=2):
            assert w-x+(m+1)*max(x-w, 0) == m*max(x-w, 0)+max(w-x, 0)
    # Normalization of the finite and infinite twists.
    for m in range(1, 13):
        assert 3*(m+1)+2 < 8*(m+2)
    # Example bands for the infinite pseudo-orbits.
    rho = F(1502, 1000)
    low = sum(rho**(-k) for k in range(1, 13))
    assert 2*low*F(4, 5) > 2*rho and low > F(19, 10)
    print("geometric prices: optimum m=4, 49/648; pseudo-orbit slack positive")


def det_terms(rows):
    for perm in permutations(range(len(rows))):
        t = F(1)
        for i, j in enumerate(perm):
            t *= rows[i][j]
        yield perm, t


def twists(states, roots):
    # W_j(p) = v_p(u_j) log p. Compute the d-th power of the
    # centered height in (4), directly, with no real logarithms.
    tests = 0
    for t in range(9, 16):
        for m in range(1, 6):
            s, dim = t-m, m+1
            for u in (list(map(F, roots[:t])), [F(1)]*t,
                      [F(3**(j % 4), 2**(j % 5)) for j in range(t)],
                      [F(n*7, 5) for n in roots[:t]]):
                vec = [states[s]*prod(u[:s])**2]
                vec.extend((u[j]/roots[j])**2 for j in range(s, t))
                # Product of the non-Archimedean coordinate maxima.
                den, g = 1, 0
                for x in vec:
                    den = den*x.denominator//gcd(den, x.denominator)
                    g = gcd(g, x.numerator)
                finite = F(den, g)
                real = states[t]*roots[t]**2
                assert real >= 1
                height_power = (finite*real)**dim * (prod(u)/prod(roots[s:t+1]))**2
                missing = [F(n)/v for n, v in zip(roots[:t], u)]
                price = prod(x.numerator**m*x.denominator for x in missing)
                upper = (states[0].denominator*real)**dim * (F(prod(roots[:s]), roots[t])*price)**2
                assert height_power <= upper
                tests += 1
    print("centered heights: (4) checked on", tests, "signed and unsigned fits")


def trace():
    assert digit(F(1, 4)) == 2 and digit(F(1, 4), 2) == 3
    x = r = F(1, 2)
    partial = F(0)
    states, roots = [x], []
    for i in range(22):
        n = digit(r, roots[-1] if roots else 0)
        roots.append(n)
        r -= F(1, n*n)
        partial += F(1, n*n)
        states.append(r)
        assert x-partial == r > 0
        if i >= 5:
            assert r < delta(n)
    assert roots[:6] == [2, 3, 4, 5, 6, 11]
    rows = []
    for s in range(5, 18, 3):
        z = [F(1, n*n) for n in roots[s:s+4]]
        assert states[s]-sum(z) == states[s+4]
        rows.append(z+[states[s+4]])
    for a, b in zip(rows, rows[1:]):
        for j in range(4):
            assert b[j]*a[j+1] > 120*a[j]*b[j+1]
    terms = dict(det_terms(rows))
    winner = terms.pop((4, 3, 2, 1, 0))
    assert winner > sum(terms.values())
    print("1/2: 22 positive cuts; five-row determinant: dominant term beats 119 others")
    twists(states, roots)


def factor(n):
    assert n > 0
    p = 2
    out = {}
    while p*p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0)+1
            n //= p
        p += 1
    if n > 1:
        out[n] = 1
    return out


def oddset(n):
    return {p for p, a in factor(n).items() if a % 2}


def packages():
    primes = iter(p for p in range(3, 5000, 2) if factor(p) == {p: 1})
    used = set()
    count = 0
    for size in (8, 16, 16):
        bases = [tuple(next(primes) for _ in range(size)) for _ in range(7)]
        for base in bases:
            assert not used.intersection(base)
            used.update(base)
        dirs = set()
        old = [0]*7
        for i in range(size):
            k = i % 7
            base = bases[k]
            power = 2+i
            n = prod(base)**power
            assert power > old[k]
            old[k] = power
            # Each vector is a multiple of its package indicator.
            assert n % (prod(base)**power) == 0
            for p in base:
                assert n % p**(power+1)
            assert all(gcd(n, prod(b)) == 1 for b in bases if b is not base)
            dirs.add(base)
            count += 1
        assert len(dirs) == 7
    assert len(used) == 7*count
    print("packages: 3 blocks, 21 disjoint bases, 40 roots")


def parity():
    total = births = 0
    for b in range(2, 301):
        for a in range(1, b):
            if gcd(a, b) > 1:
                continue
            r = F(a, b)
            u = oddset(b)
            changes = born = 0
            for _ in range(4):
                n = digit(r)
                if n < 4 or r == F(1, n*n):
                    break
                old = r.denominator
                e = r.numerator*n*n-old
                g = gcd(e, old*n*n)
                r -= F(1, n*n)
                v = oddset(r.denominator)
                assert u ^ v == oddset(g)
                oldf, nf, gf = map(factor, (old, n, g))
                for p in v-u:
                    assert oldf[p] == 2*nf[p] and gf[p] >= 3
                changes += len(u ^ v)
                born += len(v-u)
                assert changes + len(v) == len(oddset(b)) + 2*born
                total += 1
                births += len(v-u)
                u = v
    assert births > 0
    for p in (2, 3, 5, 7, 11, 13, 17, 19):
        m = p*p+1
        n, d = p*m, p**3
        b = n*n-d
        assert digit(F(1, b)) == n
        r = F(1, b)-F(1, n*n)
        assert r == F(1, p*m*m*(m*m-p))
        assert p in oddset(r.denominator)-oddset(b)
    print("parity ledger:", total, "transitions,", births, "births; 8 sharp cube examples")


def units():
    assert digit(F(1, 14)) == 4 and F(1, 14)-F(1, 16) == F(1, 112)
    assert digit(F(1, 112)) == 11 and 11**4 % 9
    count = nested_odd = 0
    for n in range(4, 501):
        for d in range(1, 2*n-1):
            if n**4 % d:
                continue
            b = n*n-d
            assert digit(F(1, b)) == n
            c = n*n*b//d
            assert F(1, b)-F(1, n*n) == F(1, c)
            assert b//gcd(b, c) == d//gcd(d, n*n)
            count += 1
            t = isqrt(d)
            if t*t == d and n % t == 0:
                y = digit(F(1, c))
                D = y*y-c
                m = n//t
                if t % 2 == 0:
                    assert (y, D) == (t*m*m-t//2, (t//2)**2)
                elif t > 1:
                    h = (t*t-1)//4
                    assert y == D-h and D == t*m*m+((t-1)//2)**2
                    assert 4*D > t**3 and h*h % D and y*y % D
                    nested_odd += 1
    # Two adjacent cubefree square losses do occur as a finite prefix.
    for u in (3, 5, 7, 11):
        n = 2*u*(u+1)
        r = F(1, n*n-4*u*u)
        for d in (4*u*u, u*u):
            n = digit(r)
            assert n*n-r.denominator == d and r.numerator == 1
            r -= F(1, n*n)
            assert r.numerator == 1 and max(factor(d).values()) <= 2
    # The two exceptional branches starting at gap 1.
    for u in range(3, 1000, 2):
        f = 4*u*(8*u*u-1)**2+(u-1)**2
        assert gcd(f, u*u-1) <= 196*192
        assert 4*u**3+(u-1)**2 == (u+1)*(4*u*u-3*u+1)
        assert gcd(4*u*u-3*u+1, u*u-1) <= 16
    assert 4*10**10-3*10**5+1 > 16**4
    assert 10**25 > (196*192)**4
    print("unit cuts:", count, "valid,", nested_odd, "odd nested obstructions; 4 two-step controls")


def fake(fresh):
    # Small rational-ratio surrogate for the asymptotic log construction.
    primes = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59)
    roots, powers = [], []
    for i in range(16):
        p = primes[i if fresh else i % 12]
        target = (1 << 128) if not i else (isqrt(roots[-1]**3)+1)*(4 if i % 2 else 8)
        lo, hi = 0, target.bit_length()
        while hi-lo > 1:
            k = (hi+lo)//2
            if p**k < target:
                lo = k
            else:
                hi = k
        n = p**hi
        assert n // p < target <= n
        powers.append((p, hi))
        roots.append(n)
    exps = {2: 4*roots[0].bit_length()+256}
    b = 2**exps[2]
    n, y = roots[:2]
    a = b//(n*n)+3*(b//(y*y))
    a += 1-a%2
    assert 2*b < (a*n*n-b)*y*y//(n*n)
    assert digit(F(a, b)) == n and a*3 < b
    f = a
    wrong = 0
    for i, (n, y) in enumerate(zip(roots, roots[1:])):
        if i:
            modulus = 1
            for p, e in exps.items():
                modulus *= p**(e//5)
            low = (b+n*n-1)//(n*n)+(b+y*y-1)//(y*y)
            a = low+(f-low) % modulus
            assert (a-f) % modulus == 0
            assert b*n*n <= (a*n*n-b)*y*y < 2*b*n*n
            assert a*roots[i-1]**2*(roots[i-1]-1)**2 < b*(2*roots[i-1]-1)
            wrong += int(not a == f)
        assert b <= a*n*n and a*(n-1)**2 < b
        assert all(a % p and f % p for p in exps)
        p, k = powers[i]
        prior = exps.get(p, 0)
        assert 2*k > prior
        mult = p**(2*k-prior)
        b *= mult
        assert b % (n*n) == 0
        f = mult*f-b//(n*n)
        assert f > 0
        exps[p] = 2*k
    assert wrong == 14
    print("fresh" if fresh else "rotating", "profile: 15 cells, 14 common-prefix congruences, 14 wrong numerators")


if __name__ == "__main__":
    margins()
    packages()
    trace()
    parity()
    units()
    fake(False)
    fake(True)
