# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exact integer check on ordinary roots, value classes and both normalized budgets."""
from fractions import Fraction as Q
from math import isqrt,gcd,prod
from collections import Counter
if not __debug__:raise RuntimeError()
stats=Counter()
def sq(x):return isqrt(x)**2==x
def check(z):
    a,q=z.numerator,z.denominator
    P=[a];B=[q];rs=[];ns=[]
    for j in range(6):
        if not z:break
        n=1+isqrt((z.denominator-1)//z.numerator)
        assert n>=5 and z==Q(P[j],B[j])
        ns.append(n);rs.append(z)
        P.append(P[j]*n*n-B[j]);B.append(B[j]*n*n)
        z-=Q(1,n*n)
    if len(ns)<2:return
    X=a*ns[0];C=a;Y=X*X-a*P[1]
    vals=[Y];D=0
    for i in range(len(ns)-1):
        F=Y+C*P[i+1]
        assert Y==C*B[i] and F==C*P[i]*ns[i]**2
        if i>0:
            vals.append(F)
            if P[i]**2==4*P[i-1]*P[i+1]:
                D|=1<<i
                h=isqrt(P[i]//P[i-1])
                assert h*h*P[i-1]==P[i] and h%2==0
                assert 2*ns[i]*h==2*ns[i-1]**2-h*h
        Y*=F;C=C*C*P[i]
    for t in range(1,len(ns)):
        H=2**(t+1)
        cost=prod(P[i]**(2**(t-i)) for i in range(t+1))
        assert (4*q)**H>=cost*ns[t]**4
        if P[t+1]:
            assert (4*q)**H>=cost*4*Q(P[t+1],B[t+1]).denominator
        stats['budget']+=1
    for mask in range(1,1<<len(vals)):
        prodval=prod(vals[i] for i in range(len(vals)) if mask>>i&1)
        indices=mask^(mask>>1)
        m=prod(rs[i].numerator*rs[i].denominator for i in range(len(vals)) if indices>>i&1)
        assert sq(prodval*m)
        stats['relations tested']+=1
        if mask&D==mask:assert sq(m);stats['halving only']+=1
        elif sq(m):
            stats['other odd' if mask&1 else 'other even']+=1
            k=mask.bit_length()-1
            # q <= (2L)^(96*2^k) with t=k+1 reduces to an integer inequality
            assert q*ns[k+1]**96<=(8*q)**(96*2**k)
for q in range(17,340):
    for a in range(1,(q-1)//16+1):
        if gcd(a,q)==1:check(Q(a,q))
for h in (2,4,8,16,32):
    n=h*(h+1)
    check(Q(1,n*n-h*h))
check(Q(3,5041))
print(stats)
assert min(stats[k] for k in ['other odd','other even','halving only'])>0
