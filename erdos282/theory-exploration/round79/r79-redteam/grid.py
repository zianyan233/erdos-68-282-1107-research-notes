# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from fractions import Fraction as F
from math import isqrt,gcd,lcm
from collections import defaultdict
if not __debug__:raise RuntimeError
def square_part(x):
    return max(i for i in range(1,isqrt(x)+1) if not x%(i*i))
def stripped(x):
    u=1;i=2
    while i*i<=x:
        while not x%(i*i):u*=i;x//=i*i
        i+=1
    return u
def root(x):return 1+isqrt((x.denominator-1)//x.numerator)
def dy(x):return 1<<(x.bit_length()-1)
Q=140;cells=defaultdict(list);rows=ties=0
for q in range(2,Q+1):
    t=square_part(q)
    for num in range(1,2*q):
        if gcd(num,q)>1:continue
        S=F(num,q)
        h=root(S);R=S-F(1,h*h)
        if not R:continue
        k=root(R)
        if k<=h:continue
        r=R-F(1,k*k)
        b=stripped(r.denominator);U=t//gcd(b,t)
        assert lcm(h,k)%(U*(b//gcd(t,b)))==0
        assert b*U*U<=h*k*t
        if b*t>h*k:ties+=1
        D=lcm(t,b);g=gcd(h,k);u=h//g;v=k//g
        assert D%(u*v)==0 and D*(u*u+v*v)%lcm(h,k)==0
        cells[h,dy(k),t].append(S);rows+=1
for (h,K,t),L in cells.items():
    L.sort()
    assert L[-1]-L[0]<F(4,K*K)
    assert all((y-x)*Q**2>=t*t for x,y in zip(L,L[1:]))
assert ties
print('real rows, shared-factor counterexamples, interval groups',rows,ties,len(cells))
for Y in (100,1000,5000):
    keep=0;large=defaultdict(list)
    for p in range(Y,2*Y):
        d=stripped(p*p+4)
        keep+=d<=8
        if d**3>Y**2:
            m=(p*p+4)//(d*d)
            assert abs(F(p*p,d*d)-m)*Y**2<=4*m
            large[m].append(F(p,d))
    assert all(len(v)==len(set(v)) for v in large.values())
    print('Y, small square part, largest large-d fiber',Y,keep,max(map(len,large.values()),default=0))
assert F(9,4)*F(3,5)/(1+F(3,5))==F(27,32)
