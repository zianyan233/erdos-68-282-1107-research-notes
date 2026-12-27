# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Small widths: check lifted CRT rotations, approximation denominator and all translated arcs."""
from math import gcd,isqrt
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
for X in (101,307,701):
    ps=[p for p in range(X,2*X+1) if all(p%i for i in range(2,isqrt(p)+1))]
    M=31
    for p in ps[::4]:
        for s in ps[::3]:
            if p==s:continue
            L=p*s
            z=s*pow(s,-1,p)-1
            z+=L*((1-z)*pow(L,-1,3)%3)
            assert z%3==1 and z%p==0 and (z+1)%s==0
            num=z%L
            assert num==s*pow(s,-1,p)-1
            for m in range(1,M+1):
                a=(m*num+L//2)//L
                if abs(m*num-a*L)*M<=L:break
            assert gcd(a,m)==1 and abs(m*num-a*L)*M<=L
            if m<5:C['short approximants']+=1;continue
            starts=[]
            for j in range(M):
                d=8+3*j
                y=(8*z+3*j*num)%(3*L)
                assert y%3==2 and y%p==0 and (y+d)%s==0
                starts.append(y);C['CRT starts']+=1
            for j in range(0,M-m+1,m):
                S=sorted(starts[j:j+m])
                assert len(set(S))==m
                # Maximum gap in units of 3L is at most 1/m+2/M.
                gap=max(v-u for u,v in zip(S,S[1:]+[S[0]+3*L]))
                assert gap*m*M<=3*L*(M+2*m)
                C['covered blocks']+=1
print(C)
