# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Double inversion and interval count checks independent of the forward box sweep."""
from fractions import Fraction as Q
from math import gcd,isqrt
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
def root(x):return isqrt((x.denominator-1)//x.numerator)+1
def phi(a):return sum(gcd(a,i)==1 for i in range(1,a+1))
for a in [1,2,6,17,60,101,210]:
    for n in (6,11,19,31):
        N=0
        for b in range(a*(n-1)**2+1,a*n*n+1):
            if gcd(a,b)!=1:continue
            N+=1;R=Q(a,b)
            assert root(R)==n
            S=R-Q(1,n*n)
            if S==0:
                C['first zero']+=1;continue
            B=a*n*n-b;m=root(S)
            assert S.numerator*gcd(B,n**4)==B
            W=S-Q(1,m*m)
            u,v=gcd(n,m),gcd(b,m)
            J=b//v
            assert gcd(a,J)==1 and gcd(J,B)<=gcd(n,B)**2
            assert a*n*n*(m-1)**2<b*((m-1)**2+n*n)
            assert a*n*n*m*m>=b*(m*m+n*n)
            L=S.numerator*m*m-S.denominator
            assert L==W.numerator*gcd(L,m**4)
            assert L<=W.numerator*(u*v)**4
            assert L*L<=16*n*n*b*B
            if W:
                assert 1/W==Q(m*m,L)*S.denominator
                q=root(W)
                assert (q-1)**2*L<S.denominator*m*m<=q*q*L
            C['heads']+=1
            C['J<n']+=int(J<n)
            C['second zero']+=int(W==0)
            C['overlap']+=int(gcd(u,v)>1)
        assert N==(2*n-1)*phi(a)
# Explicit counts from a large numerator, no iteration across the enormous denominator interval.
a=2**190*3**10*5**9
for n in (50,191):
    for m in range(n*isqrt(n),2*n*isqrt(n),11):
        f=lambda x:Q(a*n*n*x*x,n*n+x*x)
        lo,hi=int(f(m-1)),int(f(m))
        for d in (1,7,11,77):
            assert gcd(a,d)==1
            t0,t1=lo//d,hi//d
            count=sum((t1-r)//30-(t0-r)//30 for r in range(1,31) if gcd(a,r)==1)
            assert abs(count-(f(m)-f(m-1))*Q(8,30*d))<=8
            C['large a interval']+=1
s=Q(1,250)
assert Q(17,400)>4*s and Q(4,100)-11*s/8>4*s
assert Q(94,100)+3*s/2<1-s
assert Q(3,2)+s/2-Q(55,100)*Q(98,100)<1-s
assert Q(1,4)-14*s-5*s/4==Q(189,1000)
print(C)
