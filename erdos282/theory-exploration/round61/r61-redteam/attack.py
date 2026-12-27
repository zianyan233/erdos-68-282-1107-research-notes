# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Check by subtracting inverse squares directly. Exercise equality over a
quadratic extension via its squared N, not by assuming integer resonance."""
from math import isqrt,gcd
from fractions import Fraction as R
from collections import Counter
if not __debug__:raise RuntimeError
def pair(S):
    n=isqrt((S.denominator-1)//S.numerator)+1
    U=S-R(1,n*n)
    if not U:return
    m=isqrt((U.denominator-1)//U.numerator)+1
    T=U-R(1,m*m)
    A=S*n*m
    F=U*n*n*m
    Z=T*(n*m)**2
    J=(F**2+Z)/n
    G=(J**2+Z)/F
    return n,m,A,F,J,G,Z
counts=Counter()
for q in range(17,750):
    for a in range(1,(q+15)//16):
        if gcd(a,q)!=1:continue
        S=R(a,q)
        for i in range(2):
            r=pair(S)
            if not r or not r[-1]:break
            n,m,A,F,J,G,Z=r
            S-=R(1,n*n)
            u,N,B,E,K,I,Y=pair(S)
            assert u==m
            w,v=A.denominator,B.denominator
            D=A*A-2-Z*R(N*N,n**4)
            H=gcd(int(w*F),n*n)
            assert (D*w*w*H*v*v).denominator==1 and K-G==-F*D
            assert H<=(w*w*J)**2
            if F>=1:
                assert abs(D)*n<14
                assert m*m*J<9*n**3
                if D:assert n<=14*w**6*v*v*J*J
            else:assert n<4*w*w
            counts['actual']+=1
            counts['exact three']+=int(not Y)
            counts['nontrivial H']+=int(H>1)
            counts['H necessary']+=int((D*w*w*v*v).denominator!=1)
            # Construct formal N0 with D=0: B0/N0=F/n^2 and E0/N0=Z/n^2.
            N2=(A*A-2)*n**4/Z
            assert N2>0
            j0=F*Z*N2/n**4-m
            assert j0==G and (F*j0-Z)/n**2==J**2/n**2
            assert (N2*J**4/n**4)**2*G**2>=n*J**5
print(counts)
