# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Complete digit tables for an actual ordinary-pair progression.
Return pairs and triples are modular models, not claims of termination."""
from collections import Counter
from math import gcd
if not __debug__:raise RuntimeError
for D in (11,19,209):
    units=[a for a in range(1,D) if gcd(a,D)==1]
    nt=0
    for u in (i for i in units if (i*i-i-1)%D==0):
        c=Counter()
        for k in range(1,D+1):
            t=u+k*D
            n=t*t-t-1;m=t*n-t+1
            if gcd(n//D,D)>1:continue
            H=n//D*t*pow(m,-1,D)%D
            c[H]+=1
            assert (n*t*pow(m,-1,D*D)-D*H)%(D*D)==0
            nt+=1
        assert set(c)==set(units) and set(c.values())=={1}
    for T in range(1,D+1):
        bad={j*pow(a,-2,D)%D for a in units if a<=T for j in range(1,T*T//D+1) if gcd(j,D)==1}
        assert len(bad)*D<=T**3
    print('D',D,'conditional lifts',nt,'norm thresholds',D)
for p in (3,7,11,19):
    M=p*p
    vectors=Counter()
    for a in range(1,M//2+1):
        if not a%p:continue
        for x in range(1,M//2+1):
            if not x%p:continue
            for y in range(1,M//2+1):
                if not y%p:continue
                J=a*a+x*x+y*y
                if J%p:continue
                if J%M==0:assert J>=M;continue
                H=J//p*pow(a,-2,p)%p
                vectors[H]+=1
    assert set(vectors)==set(range(1,p))
    print(p,'first-order vectors',sum(vectors.values()))
