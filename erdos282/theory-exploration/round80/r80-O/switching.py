# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Cross-check the four-head census and kill the remainder by direct prime-square tests."""
from collections import Counter
from itertools import product
from math import prod
from pathlib import Path
from sys import argv

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

CASES=((1,1,1,5),(1,1,1,13),(1,1,3,3),(1,3,1,3))
TOTALS=[(83071169,28,0),(307677,4,26816),(19613517,13,471),(21951329,11,0)]

def factors(x):
    while x%2==0:x//=2
    p=3
    while p*p<=x:
        if x%p==0:
            yield p
            while x%p==0:x//=p
        p+=2
    if x>1:yield x

def simple(w,g,h,i,p):
    a,b,c,d=w[i:]+w[:i]
    f=g[i:]+h[:i]
    b*=f[0];c*=f[0]*f[1];d*=prod(f[:3]);y=prod(f)*h[i]*w[(i+1)%4]
    return bool((d**3+16*c*c*y)%p and (c*c*(c*c-4*b*d)**2+256*b**4*d*y)%p)

def mixed(w,u,v):
    for i,a in enumerate(w):
        for p in sorted(factors(a),reverse=True):
            q=p
            while a%(p*q)==0:q*=p
            if (2*min(8,p-1))**3>q*q:continue
            if all(simple(w,g,h,i,p) for g,h in product((u,v),repeat=2)):
                return p
    return None

def impossible(w,g,i,p):
    # From immediately after the p-hit, try all units. Then ALL lifts, not just
    # the critical lifts. The terminal denominator is prescribed modulo p^e.
    p2=p*p
    A=w[i]
    Y=g[i]*w[(i+1)%4]
    steps=[]
    for t in range(i+1,i+4):
        x=w[t%4]
        h=g[t%4]
        steps.append((pow(x*h,-1,p2),h*w[(t+1)%4]))
    def run(v,m):
        for t,y in steps:v=v*(v+y)*t%m
        return v
    S={r for r in range(1,p) if not (run(r,p)+Y)%p}
    for r in S:
        for a in range(r,p2,p):
            v=run(a,p2)
            if A%p2==0:
                if not (v+Y)%p2:return False
            else:
                z=v*((v+Y)//p)*pow(A//p*g[i],-1,p)%p
                if z in S:return False
    return True

def rotate(w,g):
    return min((w[k:]+w[:k],g[k:]+g[:k]) for k in range(4))

def verify(f1,f2):
    seen=Counter()
    exceptional=Counter()
    i=0
    for line in Path(f1).read_text().splitlines():
        if line.startswith("fees "):
            L=line.split()
            assert L[3]=='4000'
            assert (int(L[6]),int(L[10]),int(L[8]))==TOTALS[i]
            i+=1
        elif line.startswith("live "):
            w=tuple(map(int,line.split()[1:]))
            exceptional[rotate(w,CASES[i])]+=1
        else:
            assert line.startswith("mix ")
            G,r,*h=map(int,line.split()[1:])
            w=tuple(h)
            u=(1,1,1,13) if G==13 else (1,1,3,3)
            v=tuple(5 if i==r else 1 for i in range(4))
            assert mixed(w,u,v)
            seen[G,r]+=1
    assert i==4 and seen=={(13,3):26816,(9,3):292,(9,2):179}
    other=Counter()
    rows=[]
    for line in Path(f2).read_text().splitlines():
        if line.startswith("live "):
            v=tuple(map(int,line.split()[1:]))
            other[rotate(v[:4],v[4:])]+=1
        else:
            j,c,e,s=map(int,line.split())
            assert j==len(rows)
            rows.append((c,e,s))
    assert rows==TOTALS and exceptional==other and len(other)==56
    cert=Counter()
    for w,g in other:
        for p,i in sorted((p,i) for i,x in enumerate(w) for p in factors(x)):
            if impossible(w,g,i,p):
                cert[p]+=1
                break
        else:raise AssertionError((w,g))
    print("matched totals",TOTALS,"mixed",seen)
    print("all 56 exceptional words rejected; first witness primes",sorted(cert.items()))
if __name__=='__main__':
    if len(argv)==3:
        verify(*argv[1:])
    else:
        assert len(argv)==1
        assert impossible((269,512,931,866),CASES[0],0,269)
        assert mixed((329,646,1219,2144),CASES[1],CASES[0])
        print("small checks pass; run ./four_check.sh for both full censuses")
