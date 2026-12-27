# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Integer-lattice audit at the outside bound; real roots not required."""
from math import isqrt
from fractions import Fraction as Q
from itertools import product
from collections import Counter
if not __debug__:raise RuntimeError()
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c
def value(a,x):
    y=0
    for c in a:y=y*x+c
    return y
C=Counter()
def test(f,H):
    d=len(f)//2
    assert f[0]==1 and len(f)==2*d+1
    u=[Q(1)]
    for j in range(1,d+1):
        u.append((Q(f[j])-sum(u[i]*u[j-i] for i in range(1,j)))/2)
        assert (4**j*u[j]).denominator==1
        assert abs(u[j])<=Q(3,2)**d*(2*H)**j
    v=[16**d*(a-b) for a,b in zip(f,mul(u,u))]
    bound=16**d*((2*H)**(2*d)+(d+1)*(3*H)**(2*d))
    x=(16*H)**(4*d)+1
    assert all(c.denominator==1 and abs(c)<=bound for c in v)
    assert bound+1<x and 2*Q(3,2)**d*(2*H)**(d+1)*4**d<x
    y=value(f,x);r=isqrt(y);U=value(u,x)
    assert (r*r==y)==(not any(v))
    assert (U-Q(1,4**d))**2 < y < (U+Q(1,4**d))**2
    C['square' if y==r*r else 'other']+=1
# All roots lie in the disk of radius 3 by Cauchy for each factor.
fac=[[1,-2,1],[1,-1,-1],[1,0,2],[1,1,2],[1,2,0]]
for i in range(1,5):
    for z in product(fac,repeat=i):
        f=[1]
        for a in z:f=mul(f,a)
        test(f,3)
# Monic inversion with prescribed raw data, including exact D.
for P in [(3,12,12,3),(2,4,2,5,3),(1,16,64,64,16),(11,2,7,18,5)]:
    a=P[0];H=4*max(P)**4
    B=[1,0,-a*P[1]];c=a
    for i in range(len(P)-1):
        f=B[:];f[-1]+=c*P[i+1]
        if i:
            test(f,H)
            assert (isqrt(value(f,(16*H)**(2*(len(f)-1))+1))**2==value(f,(16*H)**(2*(len(f)-1))+1))==(4*P[i-1]*P[i+1]==P[i]**2)
        B=mul(B,f);c=c*c*P[i]
print(C)
