# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Finite tests for the product-shift appendix, using exact Gaussian rationals."""
from fractions import Fraction as F
from itertools import product
from random import Random

if not __debug__:
    raise RuntimeError("requires assertions")


def add(z,w):
    return z[0]+w[0],z[1]+w[1]


def mul(z,w):
    return z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]


def norm(z):
    return z[0]**2+z[1]**2


def power(z,s):
    a = (1,0)
    for _ in range(s):
        a = mul(a,z)
    return a


def total(it):
    z = (0,0)
    for w in it:
        z = add(z,w)
    return z


def phase(n):
    return ((1,0),(0,1),(-1,0),(0,-1))[n%4]


def one(b,s,g):
    k = len(g)
    vals = range(1,b+1)
    vec = {x:tuple(x**j for j in range(1,k+1)) for x in vals}

    def kernel(x,y):
        return phase(sum(t*u*v for t,u,v in zip(g,x,y)))

    rows = {x:total(kernel(vec[x],vec[y]) for y in vals) for x in vals}
    xi = {}
    for x,z in rows.items():
        if norm(z):
            a,c = power(z,s)
            d = norm(z)**(s//2)
            xi[x] = F(a,d),F(-c,d)
        else:
            xi[x] = 1,0
        assert norm(xi[x]) == 1
        assert mul(xi[x],power(z,s)) == (norm(z)**(s//2),0)
    counted, weighted = {}, {}
    for tup in product(vals,repeat=s):
        v = tuple(map(sum,zip(*(vec[x] for x in tup))))
        a = (1,0)
        for x in tup:
            a = mul(a,xi[x])
        counted[v] = counted.get(v,0)+1
        weighted[v] = add(weighted.get(v,(0,0)),a)
    j = sum(v**2 for v in counted.values())
    assert sum(map(norm,weighted.values())) <= j
    rowmass = 0
    for v in counted:
        expanded = total(mul(zwt,kernel(z,v)) for z,zwt in weighted.items())
        direct = power(total(mul(xi[x],kernel(vec[x],v)) for x in vals),s)
        assert expanded == direct
        rowmass += norm(expanded)
    left = norm(total(rows.values()))**(s*s)
    assert left <= b**(4*s*(s-1))*j*rowmass
    return len(counted)


def tests():
    rng = Random(28280)
    rows = dirs = 0
    for b,s,k in product((2,3,4),(2,4),(2,3,4)):
        for _ in range(5):
            g = [rng.choice((0,1,2,3)) for _ in range(k)]
            dirs += one(b,s,g)
            rows += 1
    print("double moment arrays, contracted vectors",rows,dirs)
    for d in range(100,20001):
        lo,hi = (4*d+2)//3,(7*d)//5
        assert 20*(hi-lo+1) >= d
        assert 100*d-50-80*lo+2 < 0
        assert 100*d-50-60*hi-2 >= 15*d
        assert 20*lo > 25*d
        assert 100*d*d-400 >= 80*d*d  # d^2/400 - 1/100 >= d^2/500
    rho = F(101,20)
    assert F(3,2)**4 > rho > 5
    assert rho-3 > (rho-1)/2 > 2
    print("degree endpoints",100,20000,"growth ratio",rho)
    print("PASS: finite identities only")


if __name__ == "__main__":
    tests()

