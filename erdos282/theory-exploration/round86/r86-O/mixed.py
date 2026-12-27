# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
from collections import defaultdict,Counter
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'round81/r81-O'))
from certificate import components


def eps(x):return x//2%2
def c(x):return int(x%8 in (3,5))
def sig(H,x,p,t):return (eps(H)*(1+eps(x))+t*(c(H)+c(x)+p))%2


def allowed(H,x,m,p,t,e,M):
    ss=sig(H,x,p,t)
    if e==0:
        d=x-2*m
        return ss==((1-t)*c(H)+t*c(d)+(eps(x)+eps(H))*eps(d)+c(x))%2
    u=(x-m)%(M//2)
    if not u:return True
    h=(u&-u).bit_length()-1
    return any(ss==((t+h)*c(H)+h*c(x)+t*c(U)+(eps(x)+eps(H))*eps(U))%2
               for U in (1,3,5,7) if ((U<<h)-u)%(M//2)==0)


def graph(H,M):
    G=defaultdict(set)
    for x in range(1,M,2):
      for m in range(M//2):
        good=[(p,t,e) for p in range(2) for t in range(2) for e in range(2)
              if allowed(H,x,m,p,t,e,M)]
        for b in range(1,M,2):
            w=b*(b+2*m)*pow(x,-1,M)%M
            for d in range(1,M,2):
                z=(2*m*d-w)%M
                for p,t,e in good:
                    r=t^e^1
                    if sig(H,x,p,t)^eps(x)==sig(H,z,m%2,r):
                        G[x,b,p,t].add((z,w*d%M,m%2,r))
    return dict(G)


if __name__=='__main__':
  for H in (1,3,5,7):
    for M in (16,32):
        G=graph(H,M)
        C=components(G)
        print(H,M,[(len(c),sum(u[-1]!=v[-1] for u in c for v in G[u] if v in c)) for c in C][:10])
