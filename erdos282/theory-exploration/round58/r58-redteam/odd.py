# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Backward reachability with explicit sign rules; compare forward BFS at every residue."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'r58-O'))
import filter as fw
from math import gcd
if not __debug__:raise RuntimeError()
def sign(Y,u,v):
    z=u*v
    if Y%4==0 and (u-v)%8:return False
    if Y%2==0 and (u-v)%4:return False
    # Take out 3 and 5. If another prime occurs, do not use the odd Jacobi condition.
    a=abs(z);f=1
    for p in (3,5):
        while a%p==0:
            a//=p
            w=Y%p
            if Y%8:
                k=1 if Y%2 else 2 if Y%4 else 4
                w=(Y//k)%p
            f*=0 if not w else 1 if w==1 or p==5 and w==4 else -1
    if a>1:return True
    if Y%2 and Y%4==3 and z%4==3:f*=-1
    return f==1
def backward(T,d):
    h=d%3;left=h-3;right=d+3-h
    heights=[left]+[i for i in range(1,d) if (T+i)%3]+[right]
    # node = edge with both endpoint denominators; only edge *differences* matter
    edges=set()
    for i in heights[:-1]:
        for j in heights[1:]:
            if j-i>3 or (i-j)%2==0:continue
            for b in (1,2,3,4):
                for c in (1,2,3,4):
                    if ((T+i)*c-b*(b+T+j))%5==0:edges.add((i,j,b,c))
    reach={e for e in edges if e[1]==right}
    while True:
        more={e for e in edges-reach if any(e[1]==f[0] and e[3]==f[2] and sign(T+e[1],e[1]-e[0],f[1]-f[0]) for f in reach)}
        if not more:break
        reach|=more
    return any(e[0]==left for e in reach)
table={}
for d in (4,5,7,8,10,11,13,14,16):
    table[d]=set()
    for T in range(d%3,120,3):
        y=backward(T,d)
        assert y==fw.passable(T,d),(T,d,y)
        if y:table[d].add(T)
    print(d,sorted(table[d]))
assert table[14]=={50,110}
cases={(M,y) for M in range(120) if gcd(M,30)==1 for y in range(120) if (M+y)%3==1 and all((M+d*y)%120 in table[d] for d in (7,10,13,16))}
assert len(cases)==8
assert all((M-1)%20==(y+1)%20==0 for M,y in cases)
print('negative shifts',sorted(cases))
survivors=set()
for P in range(60):
    for Q in range(60):
        if gcd(P*Q,30)!=1 or (P*Q-1)%20:continue
        for e in (0,1):
            for k in range(60):
                if (Q*k+e-1)%20 or (P*Q-Q*k-e)%3!=1:continue
                for m in (1,2,3):
                    delta=Q-2*P
                    if (delta*k+2*e-1-m*P)%60==0:
                        survivors.add((m,e,P%20,Q%20,delta%20,k%20))
print(sorted(survivors))
assert survivors=={(1,1,1,1,19,0),(2,0,9,9,11,9),(2,0,19,19,1,19)}
