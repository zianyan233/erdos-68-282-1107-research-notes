# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Independent arithmetic checks; no claim of the remaining carry."""
from fractions import Fraction as F
from math import gcd, lcm
if not __debug__: raise RuntimeError

def odd_ceiling(x):
    n=-(-x.numerator//x.denominator)
    return n+(n%2==0)

def L(j):return F(2,j*(j-2))

def first(x):return x-F(1,odd_ceiling(1/x))

def rotation(c,q,probe=False):
    h=F(c,q)
    j=odd_ceiling(1/h)
    a=c*j-q
    p=j*(j-2)
    d=gcd(a*(j-2),2*q)
    b=q*p//d
    assert q%d==0 and a*(2*c-a)%d==0
    r=h-F(1,j)
    den=lcm(r.denominator,L(j).denominator)
    assert F(gcd(int(r*den),int(L(j)*den)),den)==F(1,b)
    if probe:
        for v in [F(0),L(j)-r,(L(j)-r)*F(100,101),L(j)*F(100,101)]:
            assert 0<=v<L(j)
            assert first(h+v)==(v+r)%L(j)
    return b,p,a

def oddpart(d):
    assert d
    return abs(d)//(abs(d)&-abs(d))

def launch(B,W,k):
    assert k%2
    for i in range(k,k+60,2):
        assert F(1,B)<=L(i) and F(1,B)+F(1,i)<=W
        B=lcm(B,i)

for q in [35,*range(45,4001,2)]:
    Q,p,_=rotation(2,q,True)
    W=F(2,p)
    assert Q>=6000 and W>=F(5,Q)
    if q==35: assert Q==11305 and W==F(70,Q)

for Q in range(6001,20000,2):
    b,p,a=rotation(2,Q)
    d,r,c=rotation(4,Q)
    prod=1
    for u in [a,a-4]:
        for v in [c,c-8]: prod*=oddpart(u-v)
    assert prod==(9,15,15,9)[Q%8//2] and not prod%gcd(p,r)
    assert p>r and 25*r>=Q*Q and 3*p<=Q*Q
    assert F(4,Q)+F(2,r)<=F(5,Q)
    assert F(1,b)+F(1,d)<=F(128,Q*p)<=F(2,p)
    B=lcm(b,d)
    assert B>=F(Q*p*p,5625)>=p*p
    if Q<6200: launch(B,F(2,p),p)
print('two-scale estimates: 7000 moduli; initial reductions: 1979 choices')

Q=11305
s,t=[F(Q,j)%1 for j in (165,167)]
w,z=[Q*L(j) for j in (165,167)]
assert (s,t)==(F(17,33),F(116,167))
assert F(Q,165)+1<70 and 0<s<t<=w<1 and z==1-t+s<=w
for a in range(10001):
    x=F(a,10001)
    if x>=w:
        y=x-t
        assert 0<=y<=y+s<z<=w
        assert (y+s+t)%1==(x+s)%1
launch(33*Q,F(70,Q),167)
print('q=35: 10001 bridge samples; propagation to 225 verified')
