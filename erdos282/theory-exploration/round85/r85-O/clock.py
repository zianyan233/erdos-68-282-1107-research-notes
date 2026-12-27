# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
from math import gcd
from collections import Counter,defaultdict
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'round81/r81-O'))
from certificate import components,induce

def e(x):return (x//2)%2
def c(x):return int(x%8 in (3,5))
def chi(v,H):return (c(v)+e(H)*e(v))%2
def ratio(x,u,H,m):
    if u%m==0:return {0,1}
    j=(u&-u).bit_length()-1
    return {(j*(c(x)+c(H))+c(t)+(e(x)+e(H))*e(t))%2 for t in range(1,8,2) if (t*(1<<j)-u)%m==0}

def graph(H,M,gate=False):
    # M=head and denominator dyadic modulus.
    G=defaultdict(set)
    for x in range(1,M,2):
        for y in range(0,M,2):
            m=y//2;u=x-m
            if gate and u%8!=2*H%8:continue
            U=ratio(x,u,H,M//2)
            for b in range(1,M,2):
                t=b*(b+y)*pow(x,-1,M)%M
                for d in range(1,M,2):
                    z=(y*d-t)%M;v=2*y-z
                    r=chi(v,H)^e(x)
                    if r not in U:continue
                    k=r^chi(-x,H)
                    G[x,b,k].add((z,t*d%M,m%2))
    return dict(G)

if __name__=='__main__':
 for M in (16,32):
    for H in (1,3,5,7):
        G=graph(H,M);C=components(G)
        print(M,H,len(G),len(C),sorted(map(len,C),reverse=True)[:6])
        if C:
            p=min(C,key=len);print(list(p)[:8])
