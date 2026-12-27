# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Finite prime-power periods on the actual phase polynomials; no use of rational factorization."""
from pathlib import Path
import ast
from math import prod
if not __debug__:raise RuntimeError("asserts required")
source=Path(__file__).resolve().parents[4]/"math-sprint-20261215/sync-erdos282-odd-greedy-notes/updates/2026-12-21/atg-witt-jets-and-carries/experiments/residues.py"
words=ast.literal_eval(next(line.split('=',1)[1] for line in source.read_text().splitlines() if line.startswith("WORDS =")))
def scan(a,q,L=20,T=16):
    m=q**4
    def val(x):
        r=0
        while r<4 and x%q==0:r+=1;x//=q
        return r
    def row(i,x):
        return x*(x+a[(i+1)%8])*inv[i%8]%m
    inv=[pow(u,-1,m) for u in a]
    def lap(i,x):
        for j in range(i,i+8):x=row(j,x)
        return x
    rho=[0]*(T+1)
    for j in range(8):
        y=c=-a[(j+1)%8]*pow(2,-1,m)%m
        for n in range(1,T+1):
            y=lap(j,y);rho[n]+=val(y-c)
    total=kept=old=0
    for start in range(1,min(20,q+2)):
        x=start;slots=[]
        for i in range(L):
            z=-x-a[(i+1)%8]
            t=z;prev=0;periods=[]
            for n in range(1,T+1):
                t=lap(i,t)
                u=val(t-z)
                if u<=prev:continue
                assert not periods or n%periods[-1]==0
                periods.append(n)
                if u-prev>rho[n]:
                    assert val(x-z)<u
                    assert all(max(n,r)>=2*min(n,r) for j,r in slots)
                    slots.append((i,n))
                    kept+=1
                if n>1 and periods[0]==1 and all(n%j for j in range(2,n)):
                    der=1;y=z
                    for j in range(i,i+8):
                        der=der*(2*y+a[(j+1)%8])*inv[j%8]%q
                        y=row(j,y)
                    assert sum(pow(der,h,q) for h in range(n))%q==0
                    assert q==n or not (q-1)%n
                    old+=1
                prev=u;total+=1
            x=row(i,x)
    return total,kept,old
if __name__=='__main__':
    vals=[scan(w,p) for w in words for p in range(3,90,2) if prod(w)%p and all(p%i for i in range(2,p))]
    totals=list(map(sum,zip(*vals)))
    assert min(totals)>0
    print('PASS: word-prime menus',len(vals),'new levels, private slots, prime lifts',totals)
