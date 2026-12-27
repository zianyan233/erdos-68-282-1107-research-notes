# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Compare the positive and formal negative lifts on exactly the same integer chains."""
from fractions import Fraction as F
from itertools import product
from math import gcd,prod
if not __debug__:raise RuntimeError

def system(s,b):
    B=[];N=[];A=3
    for i in range(s):
        n=-(-b//A);n+=not n%2
        if b==-1:assert n==1
        else:assert b>3*A and n>=5
        assert n*A-b==A+1 and gcd(b*n,A+1)==1 and (n-1)%(A+1)==0
        B.append(b);N.append(n)
        A+=1;b*=n
    return B,N

def encode(B,z):
    return [(i+4)*x-B[i]*sum(z[i+1:]) for i,x in enumerate(z)]

def decode(B,t):
    z=[]
    for i in range(len(t)-1,-1,-1):
        x,r=divmod(t[i]+B[i]*sum(z),i+4)
        assert not r
        z.insert(0,x)
    return z

def norm(B,N,z):
    return sum(n*x*x for n,x in zip(N,z))-F(B[0],3)*sum(z)**2

count=0
for s in range(1,7):
    neg=system(s,-1)
    pos=system(s,2*prod(range(3,4+s))**2-1)
    for src,dst in [(neg,pos),(pos,neg)]:
        for z in product(range(-1,2),repeat=s):
            t=encode(src[0],z)
            assert all((v-u)%(4+i)==0 for i,(u,v) in enumerate(zip(t,t[1:]+[0])))
            y=decode(dst[0],t)
            assert encode(dst[0],y)==t
            Q=sum(F(u*u,(3+i)*(4+i)) for i,u in enumerate(t))
            assert norm(*src,z)==Q==norm(*dst,y)
            assert (sum(z)-sum(y))%3==0
            count+=1
print('exact changes of coordinates:',count)
