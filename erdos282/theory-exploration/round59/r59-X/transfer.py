# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Direct fraction test at all four-step cuts, with no squarefree hypothesis."""
from math import gcd
from fractions import Fraction as F
from collections import Counter
if not __debug__:raise RuntimeError()
def part(q):
    z=1;p=2
    while q>=p*p:
        while q%(p*p)==0:z*=p;q//=p*p
        p+=1
    return z
c=Counter()
for n in range(5,32):
    for m in range(n+1,80,3):
        for N in (m+7,n*m,2*n*m,3*n*m,5*n*m,9*n*m,10*n*m,13*n*m,25*n*m,n*m*4//3):
            y=F(1,n*n)+F(1,m*m)+F(1,N*N)
            if (n-1)**2*y>=1 or (m-1)**2*(y-F(1,n*n))>=1:continue
            q=y.denominator;b=part(q)
            r=N//gcd(N,n*m)
            for h in range(1,n):
                start=y+F(1,h*h)
                if (h-1)**2*start>=1:continue
                b0=part(start.denominator)
                A,rem=divmod(h*b0,b)
                assert not rem and b0*b0%A==0
                remr=r//gcd(r,b0)
                p=(F(N,h)**2+1)
                assert p.numerator%remr==0
                assert ((F(N,b)*b0)**2+A*A).numerator%remr==0
                c['prefix']+=1
                if remr>1:c['retained']+=1
                if remr>1 and remr!=r:c['partial']+=1
print(c)
