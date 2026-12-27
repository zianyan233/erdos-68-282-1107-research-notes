# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Remote content across two intervening roots; valid also on unfinished trajectories."""
from math import gcd,lcm,isqrt
from fractions import Fraction as R
from collections import Counter
if not __debug__:raise RuntimeError
def b(x):
    p=2;u=1
    while p*p<=x:
        if x%p==0:
            u*=p;x//=p
            if x%p==0:x//=p
        else:p+=1
    return u*x
c=Counter()
for q in range(17,850):
    for a in range(1,(q+15)//16):
        if gcd(a,q)>1:continue
        S=R(a,q);u=b(q)
        for i in range(2):
            T=S
            roots=[]
            for j in range(3):
                if not T:break
                n=isqrt((T.denominator-1)//T.numerator)+1
                roots.append(n)
                T-=R(1,n*n)
                if j==0:S1=T
                if j==1:S2=T
            if len(roots)<3:break
            n,m,N=roots
            D=lcm(n,m)
            v=b(S2.denominator)
            H=u//gcd(u,D)
            G=gcd(u,v)
            assert H==v//gcd(v,D) and H<=G and G%H==0
            assert D*H*G% (u*v)==0
            assert D*G**2>=(n-1)*(N-1)
            c['all']+=1
            if H>1:c['overhang']+=1
            if G*D<(n-1)*(N-1):c['linear fails']+=1
            if H==1 and G>1:c['bridge without overhang']+=1
            S=S1;u=b(S.denominator)
print(c)
