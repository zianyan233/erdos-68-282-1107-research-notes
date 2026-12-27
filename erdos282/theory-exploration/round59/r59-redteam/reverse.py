# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Independent backward co-reachability using denominator edges, sign table and residues."""
from math import gcd
from functools import lru_cache
from collections import defaultdict
if not __debug__:raise RuntimeError()
units=[a for a in range(35) if gcd(a,35)==1]
def ok(X,U,V):
    if X%2==0 and (U-V)%4:return False
    if X%4==0 and (U-V)%8:return False
    c=abs(U*V)
    Z=X if X%8==0 else X//gcd(X,8)
    t=1 if X%2==0 or U*V%4==1 or X%4==1 else -1
    for p in (3,5,7):
        while c%p==0:
            c//=p
            if not Z%p:t=0
            elif pow(Z,(p-1)//2,p)!=1:t=-t
    return c>1 or t==1
@lru_cache(None)
def back(T,d):
    a=[-2]+[i for i in range(1,d) if (T+i)%3]+[d+2]
    # edge (from,to,input b,output b)
    edges=set();byinput=defaultdict(set);byoutput=defaultdict(set)
    for x in a[:-1]:
        for y in a[1:]:
            if y-x>3 or not (x-y)%2:continue
            for b in units:
                for c in units:
                    if ((T+x)*c-b*(b+T+y))%35:continue
                    e=x,y,b,c
                    edges.add(e);byinput[x,b].add(e);byoutput[y,c].add(e)
    rear={e for e in edges if e[1]==d+2}
    stack=list(rear)
    while stack:
        x,y,b,c=stack.pop()
        for e in byoutput[x,b]-rear:
            if ok(T+x,x-e[0],y-x):rear.add(e);stack.append(e)
    valid={e for e in rear if e[0]==-2}
    stack=list(valid)
    while stack:
        x,y,b,c=stack.pop()
        for e in (byinput[y,c]&rear)-valid:
            if ok(T+y,y-x,e[1]-y):valid.add(e);stack.append(e)
    return {(x-d+3,y-d+3) for x,y,b,c in valid}
cases=set()
for k in range(0,840,20):
    for delta in range(19,840,20):
        P=k*delta+1;Q=P*2+delta
        if gcd(P*Q,210)>1 or (Q*(P-k)-1)%3!=1:continue
        cases.add((k%7,delta%7,P*Q%840,(-Q*k-1)%840))
print('base',len(cases))
allpairs=[23,16,6,3,2]
for i,d in enumerate(range(7,20,3)):
    cases={a for a in cases if back((a[2]+d*a[3])%840,d)}
    pairs={a[:2] for a in cases}
    assert len(pairs)==allpairs[i]
    print(d,len(cases),sorted(pairs))
assert pairs=={(0,0),(0,4)}
for k,delta,M,y in cases:
    for d in range(7,17,3):
        e=back((M+d*y)%840,d)
        required={(-6,-3),(-3,0),(0,-1),(-1,2),(2,5)}
        if d>=10:required.add((-9,-6))
        if d<=10:assert e==required
        assert required<=e
        # All paths ending at +5 must finish with the stated suffix.
        cur=5;out=8
        for expected in (2,-1,0,-3,-6)+((-9,) if d>=10 else ()):
            pred={a for a,b in e if b==cur and (cur==5 or ok(M+d*y+d-3+cur,cur-a,out-cur))}
            assert pred=={expected},(d,cur,pred)
            out,cur=cur,expected
print('mandatory suffixes checked',len(cases)*4)
