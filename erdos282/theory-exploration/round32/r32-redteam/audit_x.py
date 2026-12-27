# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exact fraction oracle; no use of the generating recurrence to choose roots."""
from math import isqrt,gcd
from fractions import Fraction as F
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
def oracle(r):
    n=isqrt(r.denominator//r.numerator)+1
    assert (n-1)**2<1/r<n*n
    return n,r-F(1,n*n)
def obs(r):
    n,s=oracle(r)
    g2=n*n-1/r
    g=F(isqrt(g2.numerator),isqrt(g2.denominator))
    assert g*g==g2
    m,t=oracle(s)
    c=2*m-2*n*n/g+g
    if c!=g and c!=0:
        D=s.numerator;U=(4*c*D).denominator
        B=U*D*(g*g-c*c);L=D*m*m-s.denominator
        assert B.denominator==1 and t.numerator*B**4%L==0
        assert F(4*U*L-B,4*U*D*c)==m
        assert g*(2*m+g-c)==2*n*n
        C['regular']+=1
    elif c==g:
        assert m*m-1/s==n*n
        C['collision']+=1
    else:
        assert m*m-1/s==g*g/4
        C['halving']+=1
    return c==0,s
for v in range(1,5):
    for u in range(1,9*v):
        if gcd(u,v)!=1:continue
        g=F(u,v)
        for n in range(43,151):
            obs(1/(n*n-g*g))
for J in range(1,8):
    X=4**J
    for n in range(X,2*X,2**J):
        r=F(1,n*n-4**J)
        for k in range(J):
            ok,r=obs(r)
            assert ok and r.numerator==1
        z,s=oracle(r)
        assert z*z-1/r==1
        C['lower']+=1
# DD and exit, including non-power-of-two starting gaps.
for g in range(4,49,4):
    for n in range(g*g+1,g*g+350):
        if n*n%g:continue
        r=F(1,n*n-g*g);j=0
        while True:
            z,_=oracle(r)
            h=isqrt(int(z*z-1/r))
            yes,s=obs(r)
            if not yes:break
            r=s;j+=1
            assert n%2**j==g%2**j==0
        if j<2:continue
        assert z>97*h**5
        y,t=oracle(s);w,u=oracle(t)
        if h==1:
            assert z%2 and y==z*z and u.numerator*64>=z*z
            C['unit exit']+=1
        else:
            q=gcd(h,z*z);q=h//q
            assert s.numerator==q*q and t.numerator*h**8*q**7>=y
            C['other exit']+=1
assert min(C['unit exit'],C['other exit'])>0
print('PASS',C)
