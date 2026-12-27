# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Direct hits from prime multiples vs reflected CRT, independent interval selection, bin tests."""
from itertools import combinations
from math import isqrt
from collections import Counter
from bisect import bisect_left,bisect_right
if not __debug__:raise RuntimeError()
C=Counter()
def test(X,b,h):
    P=[p for p in range(X,X*11//10+1) if all(p%i for i in range(2,isqrt(p)+1))]
    V=2*X**2
    F={}
    for p in P:
        for y in range(p,V+1,p):
            F.setdefault(y,[]).append(p)
    Q=sorted(F)
    A=[]
    gaps=[d for d in range(8,b+1,3) if 2*d>b]
    for y in Q:
        if y%3!=2:continue
        for d in gaps:
            for p in F[y]:
                for s in F.get(y+d,()):
                    if 2*y+d<3*p*s:
                        A.append((y,y+d+4))
    assert len(A)==len(P)*(len(P)-1)//2*len(gaps)
    # Independent dynamic programming over starts, including ties and closed ends.
    A.sort()
    dp=[0]*(len(A)+1)
    for i in range(len(A)-1,-1,-1):
        dp[i]=max(dp[i+1],1+dp[bisect_right(A,(A[i][1],V+1))])
    H=[]
    for l,r in sorted(A,key=lambda x:x[1]):
        if not H or H[-1]<l:H.append(r)
    assert len(H)==dp[0]
    for l,r in A:assert H[bisect_left(H,l)]<=r
    limit=2*isqrt(b)
    low=[(l,r-4) for l,r in A if bisect_right(Q,l+4*b)-bisect_left(Q,l-4*b)<=limit]
    S={w for z in low for w in z}
    assert len(S)<=limit*len(H)
    cnt=Counter(z//h for z in S)
    energy=sum(v*v for v in cnt.values())
    assert energy<=len(S)+6*h*len(P)**2
    dist={s:min(abs(s-z) for z in H) for s in S}
    near={x for x in S if dist[x]<=h}
    assert len(near)**2<=4*len(H)*energy
    far={x for x in S if h<dist[x]<=2*b}
    fc=Counter(x//h for x in far)
    a=sum(x in far and y in far for x,y in low)
    assert len(low)-a<=4*limit*len(near)
    assert a<=4*(2*((b+h-1)//h)+1)*sum(v*v for v in fc.values())
    C['D labels']+=len(A);C['packed']+=len(H);C['high']+=len(A)-len(low)
    C['low both far']+=a;C['both-or-one near']+=len(low)-a
for X in (250,400,700,1100):
    for b,h in ((20,2),(44,3),(71,5)):
        test(X,b,h)
assert C['packed']<C['D labels'] and C['high'] and C['low both far']
print(C)
