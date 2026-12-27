# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Check candidate placement on two bands and count collisions using the smaller band only."""
from math import isqrt
from collections import Counter
if not __debug__: raise RuntimeError()
def primes(X):
    return [p for p in range(X,2*X+1) if all(p%i for i in range(2,isqrt(p)+1))]
Y=1201
S=primes(Y)
for X in [11,29,101,307,1201]:
    P=primes(X)
    M=31
    left=Y**3+391
    W=X*Y//2
    D=Counter()
    for p in P:
        for s in S:
            if p==s:continue
            L=p*s
            z=s*pow(s,-1,p)-1
            z+=L*((1-z)*pow(L,-1,3)%3)
            u=8*z
            for j in range(M):
                d=8+3*j
                y=left+(u-left)%(3*L)
                assert y%p==0 and (y+d)%s==0 and y%3==2
                if y+d+4<=left+W:
                    D[y,d]+=1
                u+=3*(s*pow(s,-1,p)-1)
    def k(n,ps):return sum(n%p==0 for p in ps)
    assert all(v==k(y,P)*k(y+d,S)-k(__import__('math').gcd(y,d),set(P)&set(S)) for (y,d),v in D.items())
    multi={y for y,d in D if k(y,P)>1}
    cost=sum(k(y,P) for y in multi)
    bound=sum((left+W)//(p*r)-(left-1)//(p*r) for p in P for r in P if p!=r)
    assert cost<=bound and D
    print('X',X,'labeled',sum(D.values()),'multi y',len(multi),'cost',cost,'bound',bound)
