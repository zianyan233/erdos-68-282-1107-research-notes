# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Terminal penultimate root: pressure test exact sum-of-squares divisor from the whole prefix."""
from fractions import Fraction as F
from math import isqrt,gcd,lcm
from collections import Counter
from itertools import product
if not __debug__:raise RuntimeError()
def sf(n):
    t=2
    while t*t<=n:
        while n%(t*t)==0:n//=t*t
        t+=1
    return n
C=Counter()
for x,m in product(range(4,14),range(6,41)):
    if m<=x:continue
    for n in range(m+1,91):
        for N in (n*n,n*n+1,2*n*n,n**3,x*m*n,3*x*m*n):
            if N<=n:continue
            roots=(x,m,n,N)
            S=F()
            for z in roots[::-1]:
                S+=F(1,z*z)
                if S*(z-1)**2>=1:break
            else:
                q=S.denominator;P=x*m;G=q*(P*n)**2//(N*N);d=sf(G);h=isqrt(q//d)
                assert (q*(P*n)**2)%(N*N)==0
                g=isqrt(G//d)
                assert d*g*g==G and h*P*n==g*N
                assert (q*P*P+G)%(n*n)==0
                # gcd-free part after removing common content
                u=gcd(h*P,g)
                T=(h*P//u)**2+(g//u)**2
                assert (d*u*u*T)%(n*n)==0
                W=lcm(x,m,n)
                for p in (3,7,11,19,23,31,43,47,59,67,71,79,83):
                    v=1
                    while W%(v*p)==0:v*=p
                    assert G%(v*v)==0
                    C['inert present']+=int(v>1)
                C['tails']+=1
                C['primitive']+=int(u==1)
                C['small G']+=int(G<n)
print(C)
