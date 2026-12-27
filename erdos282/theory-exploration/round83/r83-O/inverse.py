# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Exact CRT construction with backwards prime-power lifting for fee-free words."""
from fractions import Fraction
from math import prod

def roots(x,y,c,p,m):
    R=[v for v in range(1,p) if (v*(v+y)-x*c)%p==0]
    k=p
    while k<m and R:
        A=[]
        for v in R:
            u=(2*v+y)%p
            a=(x*c-v*(v+y))//k%p
            if u:A.append(v+k*(a*pow(u,-1,p)%p))
            elif a==0:A.extend(v+k*i for i in range(p))
        R=A;k*=p
    return R

def possible(X,p):
    states=set(range(1,p));m=p
    for x,y in zip(X[-2::-1],X[:0:-1]):
        q=1
        while x%(p*q)==0:q*=p
        m*=q
        states={v for c in states for v in roots(x,y,c,p,m)}
        if not states:return m,set()
    return m,states

def witness(X,S,verbose=True):
    b=0;W=1
    for p in S:
        m,V=possible(X,p)
        if verbose:print(p,m,len(V))
        if not V:return None
        b+=W*((min(V)-b)*pow(W,-1,m)%m)
        W*=m
    if b<=3*X[0]:b+=W*(1+(3*X[0]-b)//W)
    F=Fraction(X[0],b);assert F.numerator==X[0]
    for x,y in zip(X,X[1:]):
        n=-(-F.denominator//x)
        if not n%2:n+=1
        assert x*n-F.denominator==y
        F-=Fraction(1,n)
        assert F.numerator==y
    return b

if __name__=='__main__':
    X=[128,243,256,229,256,243,458,729,1024]
    print(X,witness(X,(2,3,229)))
