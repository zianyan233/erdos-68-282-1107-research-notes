# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Independent ceiling construction, including genuine examples with A,B sharing primes."""
from fractions import Fraction as F
from math import isqrt,gcd,lcm
if not __debug__:raise RuntimeError
def ceiling(r):
    return isqrt((r.denominator-1)//r.numerator)+1
def split(n):
    b=1
    for j in range(2,isqrt(n)+1):
        if n%(j*j)==0:b=j
    return n//(b*b),b
rows=ties=0
for a in range(2,28,4):
    d=a*a-1
    T,y=a,1
    for j in range(1,12):
        if j%2 and j>=3:
            R=F(4,(2*T+1)**2*(T*T-1))
            n=ceiling(R)
            R2=R-F(1,n*n);m=ceiling(R2)
            assert R2>F(1,m*m)
            for scale in range(1,22):
                M=scale*(2*T+1)*d*y
                V=M*M*R;U=lcm(M,n)**2*R2
                assert V.denominator==U.denominator==1
                # avoid factoring large integers: V=4d scale^2, U=d*(scale/gcd(scale,T/2))^2
                assert V==4*d*scale**2 and U==d*(scale//gcd(scale,T//2))**2
                D,A=split(int(V));D2,B=split(int(U));assert D==D2
                g=gcd(n,M);s=M//g;t=n//g
                k=F(2*g*B*B,2*A*t+B)
                assert k.denominator==1 and 1<=k<2*A and (2*A*k)%B==0
                assert n==k*t*(2*A*t+B)/(2*B*B)
                assert F(m,n)==F((2*A*t-B)*(A*t+B),B*(2*A*t+B))
                assert F(s*s,t*t)==V-F(U,t*t)
                rows+=1;ties+=gcd(A,B)>1
        T,y=T*a+d*y,T+y*a
print('exact ceiling examples, common factor',rows,ties)
assert ties
# Integrality filter and gcd summation checked separately.
cnt=0
for A in range(1,25):
    for B in range(1,33):
        for t in range(1,31):
            if gcd(t,B)>1:continue
            a,b=(2*A*t-B)*(A*t+B)*t,B*(2*A*t+B)
            if a<=0:continue
            g=b//gcd(a,b)
            assert (2*g*B*B)%(2*A*t+B)==0
            cnt+=1
print('minimal multipliers',cnt)
