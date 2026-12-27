# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
from math import isqrt,gcd,lcm,prod
from fractions import Fraction as F
from itertools import product
if not __debug__:raise RuntimeError("assertions required")
def same(a,b):
    return isqrt(a*b)**2==a*b
def run(D,v,depth):
    M=D;R=F(v,D*D);roots=[];rows=[]
    for _ in range(depth):
        n=isqrt((M*M-1)//v)+1
        assert (n-1)**2*R<1<=n*n*R
        if n*n*R==1:break
        g=gcd(n,M);s=M//g;t=n//g
        rows.append((M,v,n,s,t))
        R-=F(1,n*n);roots.append(n)
        M*=t;v=t*t*v-s*s
        assert M==lcm(D,*roots) and R*M*M==v>0
    return rows
def check(w):
    tests=loss=0
    for j,(M,V,n,s,t) in enumerate(w):
        old=[r for r in w[:j] if same(r[1],V)]
        assert M%prod(r[4] for r in old)==0
        if any(gcd(r[4],s)>1 for r in old):loss+=1
        if j<2 or not same(w[j-2][1],V):continue
        A,B,_,h,k=w[j-2]
        P=prod(r[4] for r in w[:j-2] if same(r[1],V))
        E=lcm(P,h)*k
        bound=gcd(h,s)*gcd(k,s)*prod(gcd(r[4],s) for r in w[:j-2] if same(r[1],V))
        assert A%lcm(P,h)==0 and M%lcm(E,s)==0 and bound%gcd(E,s)==0
        assert s*P*h*k<=M*bound*gcd(P,h)
        tests+=1
    return tests,loss
def main():
    w=run(56,30,7)
    assert [r[1] for r in w]==[30,494,10,794,1546,10,42474]
    print('fixed reset:',[r[1] for r in w])
    L=[check(run(D,v,6)) for D in range(10,161) for v in range(1,min(120,(D*D-1)//49)+1)]
    print('histories, ABA ledger checks, noncoprime overlaps:',len(L),sum(x for x,y in L),sum(y for x,y in L))
    assert sum(x for x,y in L)>0 and sum(y for x,y in L)>0
    count=0
    for w in product(range(2),repeat=14):
        if any(x==y==z for x,y,z in zip(w,w[1:],w[2:])):continue
        count+=1
        for i in range(7,12):
            if w[i]==w[i+1]:assert w[i-1]!=w[i] and w[i+1]!=w[i+2]
        if all(w[i]!=w[i+1] for i in range(7,12)):
            for i in (8,9):assert w[i]==w[i+2]!=w[i+3]
    print('binary no-triple words:',count)
    assert count==1220
    e=F(1,10**16);d=F(1,10000);D=F(1,100)
    assert 8200*F(1,10**21)<e and 2**13*(1+e)<8200
    assert F(40000,2*10**9)+3*10**9*e+e<d-2*e and 27*d<D
    assert F(149,100)**7/12>1+5*D and F(149,100)**8/12>F(3,2)+7*D
    print('PASS: finite arithmetic, history inequalities, pattern indices, constant slack')
if __name__=='__main__':main()
