# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from math import gcd,isqrt,lcm,prod
from fractions import Fraction
from collections import defaultdict
if not __debug__:raise RuntimeError

def sqpart(n):
    p=d=1
    while (p+1)**2<=n:
        p+=1
        while n%(p*p)==0:n//=p*p;d*=p
    return d
count=extra=shared=0
groups=defaultdict(dict)
for n in range(2,58):
    for N in range(n+1,400):
        R=Fraction(1,n*n)+Fraction(1,N*N)
        if (n-1)**2*R>=1:continue
        den=R.denominator
        m=den//sqpart(den)
        for j in (1,2,6):
            M=m*j;V=int(M*M*R)
            assert M*M*R==V
            g=gcd(n,M);S=M//g
            assert n*S%N==0
            k=n*S//N;d=gcd(k,S);y=k//d
            assert V%(d*d)==0 and g%y==0
            assert n*n-1/R==Fraction((g*k)**2,V)
            F=sqpart(V)
            for q in (1,2,3,5,6,7,12):
                if M%q:continue
                W=M//q;D=gcd(F,W)
                assert M%(D*y)==0 and q*D%d==0
                count+=1;extra+=d>D;shared+=gcd(y,D)>1
                if j==1 and n<26:
                    groups[W,V][Fraction(n,q)]=(q,n,g,y,D)
many=0
for (W,V),group in groups.items():
    if len(group)<2:continue
    many+=1
    Q=max(t[0] for t in group.values())
    m=len(group);c=m*(m+1)//2
    assert prod(t[2] for t in group.values())<=W*Q**c
    assert prod(t[3] for t in group.values())*next(iter(group.values()))[4]<=W*Q**c
    assert sum((n*Q-1)**2*V<(q*Q*W)**2 for q,n,*_ in group.values())<=1
print('pairs, d>D, noncoprime y and D, multiple direction groups',count,extra,shared,many)
