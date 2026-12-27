# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Test exact rational identities without constructing a fictitious real tail.
Late x may meet only one component of D. Deliberately test wrong scaling."""
from fractions import Fraction as F
from math import gcd
if not __debug__:raise RuntimeError
def residue(q,m):
    return q.numerator*pow(q.denominator,-1,m)%m
D=11*19;M=D*D
count=wrong=0
for u in range(1,D):
    if (u*u-u-1)%D:continue
    for t in range(u+D,u+M+1,D):
        n=t*t-t-1;m=t*n-t+1
        if gcd(n//D,D)>1:continue
        for a in (-7,1,5):
            # Solve the two independent local equations with two unit terms
            # per prime, convert inverses into actual positive root residues.
            xs=[]
            for p in (11,19):
                P=p*p
                target=residue(F(n*t,m)-1,P)
                square={k*k%P:k for k in range(1,P) if k%p}
                i,j=next((i,square[(target-i*i)%P]) for i in square.values() if (target-i*i)%P in square)
                for v in (i,j):
                    k=n//p*pow(v,-1,P)%P
                    while not k%(D//p):k+=P
                    xs.append(p*k)
            z=[residue(F(a*n,x),M) for x in xs]
            J=a*a+sum(k*k for k in z)
            assert J%D==0 and J%M
            assert J%M==residue(F(a*a*n*t,m),M)
            wrong+=bool(J%M!=0)
            count+=1
assert count==wrong==2160
print('mixed supports',count,'killed by dropping the input digit',wrong)
