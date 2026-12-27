# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Independent integer checks for overlap.md; no asymptotic inference."""
from fractions import Fraction as F
from math import comb, gcd, isqrt
from random import Random

if not __debug__:
    raise RuntimeError("requires assertions")


def eval_poly(poly, x):
    y = 0
    for c in reversed(poly):
        y = c+x*y
    return y


def translated(f, w, h):
    return [h**j * sum(comb(i,j)*f[i]*w**(i-j) for i in range(j,len(f)))
            for j in range(len(f))]


def determinant(a):
    a = [list(row) for row in a]
    sign, previous = 1, 1
    for j in range(len(a)-1):
        idx = next((i for i in range(j,len(a)) if a[i][j]), None)
        if idx is None:
            return 0
        if idx != j:
            a[idx], a[j] = a[j], a[idx]
            sign *= -1
        pivot = a[j][j]
        for i in range(j+1,len(a)):
            for k in range(j+1,len(a)):
                b, rem = divmod(pivot*a[i][k]-a[i][j]*a[j][k], previous)
                assert not rem
                a[i][k] = b
            a[i][j] = 0
        previous = pivot
    return sign*a[-1][-1]


def sylvester(f, p):
    m, d = len(f)-1, len(p)-1
    b = [[0]*i + f + [0]*(d-1-i) for i in range(d)]
    b += [[0]*i + p + [0]*(m-1-i) for i in range(m)]
    return determinant(b)


def resultant_test():
    rng = Random(80282)
    rows = common = nonunit = skipped = 0
    for i in range(1200):
        m, d = rng.randint(1,5), rng.randint(1,6)
        f = [rng.randint(-30,30) for _ in range(m)]+[rng.randint(1,15)]
        p = [rng.randint(-50,50) for _ in range(d)]+[2*rng.randint(0,20)+1]
        if gcd(*f) != 1:
            skipped += 1
            continue
        w, prime = rng.randint(-100,100), rng.choice((3,5,7,11,13,17))
        s, J = 31, 5
        h = prime*2**s
        at = eval_poly(f,w)
        if at % prime == 0 or at % (2**J) == 0:
            skipped += 1
            continue
        u = translated(f,w,h)
        c = gcd(*u)
        assert h**m % c == 0 and 2**J % c == 0
        nonunit += c>1
        det = sylvester(u,p)
        assert det and (det - at**d * p[-1]**m) % (2**s) == 0
        for j in range(1,31):
            a = w+j*h
            assert eval_poly(f,a) == eval_poly(u,j)
            g = gcd(eval_poly(u,j), eval_poly(p,j))
            assert det % g == 0
            common += g > 1
            rows += 1
    return rows, common, nonunit, skipped


def input_grid():
    rng = Random(80281)
    rows = term = cuts = 0
    for q in (61,257,504,840,1024,3600,10**6+3):
        for _ in range(300):
            a = rng.randint(1, q*3//5)
            r, prod, total, oldn = F(a,q), 1, gcd(a,q), 1
            for _ in range(11):
                if not r:
                    term += 1
                    break
                n = max(oldn+1, 1+isqrt((r.denominator-1)//r.numerator))
                oldn = n
                b = r.denominator
                loss = gcd(n,q*prod)
                r -= F(1,n*n)
                factor, rem = divmod(b*n*n,r.denominator)
                assert not rem and gcd(b,n*n)**2 % factor == 0
                assert loss**4 % factor == 0
                prod *= n
                total *= factor
                assert q*prod**2 == total*r.denominator
                rows += 1
                cuts += factor>1
    return rows, cuts, term


if __name__ == "__main__":
    print("resultant evaluations, nonunit gcds, translated contents, skipped pairs", resultant_test())
    print("true grid steps, actual cancellations, finite stops", input_grid())
    print("PASS: finite identities only")

