# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Generate by reduced b, use integer comparisons, not reciprocal-root expansion."""
from fractions import Fraction as F
from math import gcd,isqrt
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
for a in range(1,7):
    for n in range(3,85):
        for b in range(a*(n-1)**2+1,a*n*n):
            if gcd(a,b)!=1:continue
            k=gcd(n,b);V=n//k;U=(a*n*n-b)//k;z=b//k
            A=a*V*V
            assert gcd(U,A)==1 and A*k-U==z
            sn=a*n*n-b;sd=b*n*n
            g=gcd(sn,sd);sn//=g;sd//=g
            m=1+isqrt((sd-1)//sn)
            L=sn*m*m-sd
            w=L//gcd(L,sd*m*m)
            assert 0<=L<sn*(2*m-1) and L==w*gcd(L,m**4)
            u=gcd(m,k);v=gcd(m,z)
            assert L<=w*(V*u*v)**4
            C['tests']+=1;C['zero']+=int(not w)
            C['overlap']+=int(gcd(u,v)>1)
            for d,base in [(u,k),(v,z)]:
                j=base//d
                if base==z:
                    assert gcd(d,A)==gcd(j,A)==1 and (d*j+U)%A==0
                    x2=F((d*j+U)**2*j,(a*V)**2*U*d)
                else:x2=F(V**2*j*j*(A*d*j-U),U)
                assert x2==F(sd,sn*d*d)
                assert m%d==0 and (m-1)**2<d*d*x2<=m*m
                C['large d']+=int(d>j)
print(C)
eps=F(1,1000);sig=F(1,100)
assert -F(1,10)+8*sig+F(9,2)*eps<-sig
assert (1-eps)/2-3*eps>=F(496,1000)
assert F(3,2)-eps/2-(1+2*eps)>F(495,1000)
assert F(496,1000)-(F(1502,1000)+sig)/4>=F(118,1000)>4*sig
assert F(495,1000)/4>4*sig
print('exponent endpoints OK')
