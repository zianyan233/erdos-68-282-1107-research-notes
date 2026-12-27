# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent terminal check: exact rational periodic center and backwards deletion."""
from fractions import Fraction
from math import gcd
from collections import Counter
import sys

def primitive(L):
    return next(L[:j] for j in range(1,len(L)+1)
                if len(L)%j==0 and L[:j]*(len(L)//j)==L)

def center(L):
    c=0
    for u,v in L:c=4*c+4*u+v
    x=Fraction(c,4**len(L)-1)
    A=[]
    for u,v in L:
        A.extend((x,2*(x-u)))
        x=4*(x-u)-v
    assert x==A[0]
    return A

def fails(L,m):
    X=[x.numerator*pow(x.denominator,-1,m)%m for x in center(L)]
    allowed=[]
    for j,x in enumerate(X):
        y=X[(j+1)%len(X)]
        assert (x-y)%2
        G={}
        for b in range(1,m,2):
            q=gcd(m,x)
            if (b+y-x)%gcd(2*x,m):continue
            d=m//q
            u=b*((b+y)//q)*pow(x//q,-1,d)%d
            G[b]={c for c in range(u,m,d) if c%2}
        allowed.append(G)
    while True:
        change=False
        for j in reversed(range(len(X))):
            G,H=allowed[j],allowed[(j+1)%len(X)]
            for b,C in list(G.items()):
                if not C&H.keys():del G[b];change=True
            if not G:return True
        if not change:return False

def main():
    masks=Counter();words=Counter()
    for line in sys.stdin:
        if line.startswith("orbit "):
            _,k,*L=line.split()
            W=primitive(tuple(tuple(map(int,s.split(','))) for s in L))
            masks[int(k)]+=1;words[W]+=1
    assert masks==Counter({2:2,6:1,18:2,22:1,34:2,35:1,38:1,50:2,51:1,54:1,55:1})
    depths=Counter()
    for W,n in words.items():
        depth=next(m for m in (2,4,8,16,32,64,128) if fails(W,m))
        depths[depth]+=n
        print(W,"graphs",n,"first empty dyadic modulus",depth)
    assert depths==Counter({16:6,32:1,128:8})

if __name__=='__main__':
    if not __debug__:raise SystemExit("assertions required")
    main()
