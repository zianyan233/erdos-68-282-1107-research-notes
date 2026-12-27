# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""R96-X: independent exact sanity checks, not a test of the Subspace Theorem."""
from fractions import Fraction as F
from math import gcd, isqrt


def atoms():
    # Several (base radius, initial exponent, weight) chains in one series.
    M = 550
    v = [F(0)]*(M+1)
    coeff = [F(0)]*(M+1)
    formal = [F(0)]*(M+1)
    for d,r,c in ((3,F(1,3),F(7,11)),(5,F(3,5),F(2,9)),(8,F(1,3),F(13,17))):
        for k in range(1,M//d+1):
            formal[k*d] += k*c*r**(k*d)
        e = d
        while e <= M:
            for k in range(1,M//e+1):
                v[e*k] += (-1)**(k-1)*k*c*r**(k*e)
                coeff[e*k] += k*c*r**(k*e)
            for k in range(1,M//(2*e)+1):
                coeff[2*e*k] -= 4*k*c*r**(2*k*e)
            c *= 4
            e *= 2
    assert v == formal == coeff
    # GCD-periodic sequences have inverse supported on divisors of the period.
    for L in range(1,44):
        a = [0] * (M+1)
        for n in range(1,M+1):
            b = gcd(n,L)
            a[n] = b**3+3*b+4 - sum(a[d] for d in range(1,n) if n%d==0)
            assert L%n == 0 or not a[n]
    print("signed atoms and GCD inversion: OK")


def series():
    # Square the predicted two leading terms of x_z, thereby avoiding radicals.
    # With t=1/Y_n^2, strip Y_n^6/(H^2 L). Compare the first two coefficients
    # by evaluating the numerator and denominator as polynomials mod t^2.
    class Pair:
        def __init__(self,c,l=0):
            self.c,self.l = F(c),F(l)

        def __mul__(self,p):
            return Pair(self.c*p.c,self.c*p.l+self.l*p.c)

        def minus_t(self,w):
            return Pair(self.c,self.l-w)

    tries = 0
    for H in range(1,30):
        for k in range(-22,37):
            delta = F(k,2)
            L = H*H - 4*delta
            if L <= 0 or not delta:
                continue
            n = Pair(1,delta)
            n2 = n*n
            m = n2.minus_t(2*delta)
            num = n2*m*m*n2.minus_t(H*H)
            den = n2.minus_t(-4*delta*delta/L)
            top = H**4-6*H*H*delta+12*delta*delta
            assert top == 12*(delta-F(H*H,4))**2+F(H**4,4) > 0
            assert num.c == den.c == 1
            assert num.l-den.l == -top/L
            tries += 1
    print("three-root coefficient, exact cases:", tries)


def ceil_root(R):
    return isqrt((R.denominator-1)//R.numerator)+1


def actual():
    yes = no = 0
    examples = []
    for H in range(1,28):
        for n in range(max(5,(H*H+3)//2),max(5,(H*H+3)//2)+150):
            R = F(1,n*n-H*H)
            assert ceil_root(R) == n
            S = R-F(1,n*n)
            m = ceil_root(S)
            V = S-F(1,m*m)
            d = F(n*n-H*m,2)
            L = H*H-4*d
            assert V == (L*n*n+4*d*d)/(n*n*(n*n-H*H)*m*m)
            if not L:
                assert H%2 == 0 and m == F(n*n,H)-F(H,2)
                assert S == F(1,m*m-(H//2)**2)
                assert V > 0 and d == F(H*H,4)
                yes += 1
            elif L > 0 and d != 0:
                no += 1
                z = ceil_root(V)
                assert F(1,z*z) <= V < F(1,(z-1)**2)
                if H > 1 and len(examples) < 3:
                    examples.append((H,n,m,z))
    assert yes and no
    print("actual Dbl:", yes, "positive L and nonzero delta:", no)
    print("exit examples (H,n,m,z):", examples)


if __name__ == "__main__":
    atoms()
    series()
    actual()

