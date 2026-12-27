#!/usr/bin/env python3
"""[EXACT COMPUTATION] Big integers and rational arithmetic for note 02."""
from fractions import Fraction as F
from math import gcd, isqrt


def tails(xs):
    assert all(2 <= a < b for a, b in zip(xs, xs[1:]))
    r, out = F(0), []
    for x in reversed(xs):
        r += F(1, x*x)
        assert F(1, x*x) <= r < F(1, (x-1)**2)
        out.append(r)
    return out[::-1]


def minimal(r, a, m):
    # Sufficient (stronger than necessary); no large integer factorization.
    assert r*m*m == a and gcd(a, m) == 1


def double():
    t, u = 5, 1
    for i in range(1, 30):
        assert t*t+1 == 26*u*u
        d = 4*t*t+3
        z = t*d
        L = 4*z*z+3
        b = z*L
        g = 2*u*(4*t*t+1)*(4*z*z+1)
        assert 2*(b*b+1) == 13*g*g
        xs = (d, 6*z, g, g*b)
        s, _, r3, _ = tails(xs)
        num = (36*t*t+1)*L*L+234
        assert r3 == F(13, 2*b*b) and s == F(num, (6*b)**2)
        assert (num-81*d) % (d*d) == 0
        cancel = (6*b)**2//s.denominator
        assert cancel % d == 0 and cancel <= 36*243**2*81*234**2*d
        if i in (1, 2, 3, 29):
            assert cancel == d
        if i == 1:
            assert s.denominator == 104335256760414300
        if i == 29:
            assert t == 876768728709462987643125734145262226733982861942779707285
            assert d % 361 == 0 and (6*b) % 19 == 0
            assert (s*(6*b//19)**2).denominator == 1
            print('[EXACT COMPUTATION] 29th pair: t =', t, '; d mod 361 =', d % 361)
        t, u = 51*t+260*u, 10*t+51*u
    print('[EXACT COMPUTATION] double: 29 greedy words; witness verified')


def quintic():
    common = [x for x in range(59) if (9*x*x+9*x+1) % 59 == (16*x*x+20*x+5) % 59 == 0]
    assert common == [50] and pow(50, 29, 59) == 58
    assert 50 not in {i*i % 59 for i in range(59)}
    for s in range(1, 501):
        v = 16*s**4+12*s*s+1
        b = s*(16*s**4+20*s*s+5)
        assert b*b+1 == (s*s+1)*v*v and gcd(v, 3*s*b) == 1
        r1, r2, r3 = tails((v, 3*s*b, b*v))
        x, f = s*s, b//s
        assert 18*x*x*f*f-v**3-9*x*v == 512*x**6+2304*x**5+2400*x**4+576*x**3-138*x*x-45*x-1 > 0
        assert 2*v*v-27*x*x*f == 80*x**4+228*x**3+217*x*x+48*x+2 > 0
        assert v**3*r2 < 2 and (3*s*b)**3*r3 < 2
        minimal(r1, 9*s**4+9*s*s+1, 3*s*b)
        minimal(r2, v*v+9*s*s, 3*s*b*v)
    print('[EXACT COMPUTATION] quintic: 500; common root mod 59:', common)


def cross():
    for t in (31, 32, 33):
        r1, r2, _ = tails((5, 35, 7*t))
        minimal(r1, 2*t*t+1, 7*t)
        minimal(r2, t*t+25, 35*t)
        assert (50*t*t+25) % 25 == 0 and gcd(t, 5) == 1
        print('[EXACT COMPUTATION] t, A1, M1, A2, M2:', t, 2*t*t+1, 7*t, t*t+25, 35*t)


def dyadic():
    X = 16
    ps = [p for p in range(X, 2*X) if all(p % k for k in range(2, isqrt(p)+1))]
    accepted = 0
    for c in ps:
        for k in ps:
            if c == k:
                continue
            bad = 0
            for t in range(X*X, 2*X*X):
                a2, a1 = t*t+1, (k*k+1)*t*t+1
                m = c*k*t
                if gcd(a1*a2, c*k) != 1:
                    bad += 1
                    continue
                r1, r2, _ = tails((c, c*k, m))
                minimal(r1, a1, m)
                minimal(r2, a2, m)
                accepted += 1
            assert bad <= 8*(X+1)
    assert accepted > 0
    print('[EXACT COMPUTATION] dyadic X=16 accepted:', accepted)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('verification requires assertions')
    double()
    quintic()
    cross()
    dyadic()
