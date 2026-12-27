# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Square-polynomial classification by Laurent obstruction; exact rational values checked separately."""
from itertools import product
from collections import Counter
if not __debug__:raise RuntimeError()
def mul(A,B):
    H=[0]*(len(A)+len(B)-1)
    for j,x in enumerate(A):
        for k,y in enumerate(B):H[j+k]+=x*y
    return H
def add(A,B):
    v=[0]*max(len(A),len(B))
    for H in A,B:
        for i,c in enumerate(H):v[i]+=c
    return v
def square(A):
    assert len(A)%2 and A[-1]==1
    d=len(A)//2
    S=[1]
    for j in range(1,d+1):
        t=A[-1-j]-sum(S[i]*S[-i] for i in range(1,j))
        if t%2:return False
        S.append(t//2)
    return mul(S,S)==A[::-1]
def test(P):
    k=len(P)-2;a=P[0]
    Y=[-a*P[1],0,1];C=a;factors=[Y];U=[]
    for i in range(k+1):
        F=add(Y,[C*P[i+1]])
        factors.append(F);U.append(C*P[i]);C=C*C*P[i]
        Y=mul(Y,F)
    co=[]
    for i in range(k+1):
        A=[U[i]]
        for j,F in enumerate(factors):
            if j!=i+1:A=mul(A,F)
        co.append(A)
    for w in product((-1,0,1,2),repeat=k):
        bad=any(w[i-1] and P[i]**2!=4*P[i-1]*P[i+1] for i in range(1,k+1))
        for b in (-1,0,1):
            N=[b*C*P[-1]]
            for v,H in zip((1,)+w,co):N=add(N,[v*c for c in H])
            f=mul(Y,N);assert f[-1]==a*a and len(f)==2*len(Y)-3 and not any(f[1::2])
            g=[c*a**(len(f)-3-i) for i,c in enumerate(f[:-2])]+[0,1]
            ok=square(g)
            if b or bad:assert not ok;stats['pole']+=1
            elif not any(w):assert ok;stats['trivial']+=1
            else:stats['D square' if ok else 'D nonsquare']+=1
stats=Counter()
for p in ([1,16,64,64,16],[2,3,5,7],[1,4,4],[3,6,3,5,7],[2,8,8,2],[5,4],[1,1,1,1,1]):
    test(p)
print(stats)
assert stats['D square'] and stats['D nonsquare']
