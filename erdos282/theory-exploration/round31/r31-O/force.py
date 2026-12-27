# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Check clean phases, single-digit losses and directed collision tests."""
import scan
from itertools import product
if not __debug__:raise RuntimeError()
def block(i,j,p):
    A=scan.words[i]*3
    R={}
    for x in range(1,p):
        y=x;d=1
        for k in range(j,j+8):
            a=A[k];c=A[k+1]
            if not y%p:break
            d=d*(2*y+c)%p
            if a%p:
                y=y*(y+c)*pow(a,-1,p*p)%(p*p)
                d=d*pow(a,-1,p)%p
            else:
                assert a% (p*p)
                if not (y+c)%p:
                    v=y*(y+c)//p*pow(a//p,-1,p)%p
                    if d:R[x]=d*pow(a//p,-1,p)%p
                    else:
                        if (i,j,p)==(4,2,7):assert v==6
                        elif (i,j,p)==(2,6,23):assert v==19
                        else:assert v not in scan.menu(A[:8],p)[(k+1)%8]
                break
    return R
def clean(i,j,p):
    A=scan.words[i]
    for q in range(2,40):
        if q==p or any(q%d==0 for d in range(2,q)) or all(a%q for a in A):continue
        V=scan.menu(A,q)[j]
        if (i,q)==(4,7):
            assert not block(4,2,7)
            x=6
            for k in range(2,4):x=x*(x+A[k+1])*pow(A[k],-1,7)%7
            if j==4:V={x}
        if (i,q,j)==(2,23,6):
            assert not block(2,6,23)
            V={19}
        if (i,q,j)==(2,19,4):continue # checked separately
        assert all((x+y+A[(j+1)%8])%q for x,y in product(V,repeat=2)),(i,j,q,V)
for i,j,p in [(0,6,11),(1,5,19),(2,6,19),(2,4,29),(3,7,37),(4,4,37),(4,0,37)]:
    clean(i,j,p)
    A=scan.words[i]*3
    X={x:d for x,d in block(i,j,p).items() if x in scan.menu(A[:8],p)[j]}
    c=A[j+1]
    t=next(t for t in range(j+1,j+9) if A[t-1]%p==0)%8
    Z=block(i,t,p)
    print('block',i,j,p,X,'then',t,Z)
    for x,d in X.items():
        y=(-c-x)%p
        assert y!=x
        if y not in X:continue
        assert X[y]==-d%p
        r=X[y]*(2*x+c)%p
        hits=[(a,b) for a,b in product(Z,repeat=2) if (b-a)%p==r]
        if (i,j)==(2,6):
            assert r==5
            for a,b in hits:
                def move(v):
                    for u in (2,3):v=v*(v+A[u+1])*pow(A[u],-1,p)%p
                    return v
                for f,g in product([a,b],repeat=2):assert (move(f)+move(g)+A[5])%19
            assert all((2*move(z)+A[5])%19 for z in Z)
        elif (i,j)!=(4,0):
            if i!=3:assert not hits
            if i==3:assert d not in (1,p-1)
            elif i!=4:assert all(d*e%p not in (1,p-1) for e in Z.values())
print('PASS')
