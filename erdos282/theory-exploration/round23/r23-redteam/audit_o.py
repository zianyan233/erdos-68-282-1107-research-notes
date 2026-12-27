# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Independent displacement factorization by direct integer arithmetic on auxiliary examples."""
from math import gcd
if not __debug__:raise RuntimeError('assertions required')
def order(x,p):
    assert x
    k=0
    while x%p==0:k+=1;x//=p
    return k
def odd(x):return x>>order(x,2)
def mob(seq):
    out=[1]
    for j,x in enumerate(seq,1):
        e=odd(x)
        for t in range(1,j):
            if j%t==0:
                assert e%out[t]==0
                e//=out[t]
        out.append(e)
    return out
def test(seed,T=7,W=7):
    orbit=[seed]
    for _ in range(T+W):
        x=orbit[-1];orbit.append(x*(x+1))
    # F=x(x+1), at c=-1/2 the orbit stays in (-1,0); track exact fraction.
    a,b=-1,2;M=[1]
    for _ in range(T):
        a,b=a*(a+b),b*b
        M.append(odd(2*a+b))
    slots=[];raw=critical=0
    for i in range(W):
        x=orbit[i]
        D=[orbit[i+j]+x+1 for j in range(1,T+1)]
        HH=mob(D)
        for n in range(1,T+1):
            H=HH[n]
            R=H//gcd(H,M[n])
            if gcd(H,2*x+1)>1:critical+=1
            for j,m,K,V in slots:
                if 2*min(m,n)>max(m,n):
                    if gcd(H,K)>1:raw+=1
                    assert gcd(R,V)==1
            slots.append((i,n,H,R))
    return raw,critical
r=[test(i,6,6) for i in range(1,23)]
print("PASS: auxiliary displacement tests, raw overlaps and critical contacts",list(map(sum,zip(*r))))
# Real evidence of a lifting exception, counted using least returns not divisor heuristics.
def per(q,x):
    y=x
    for n in range(1,q+1):
        y=y*(y+1)%q
        if y==x%q:return n
    return 0
assert [per(11**e,2) for e in range(1,5)]==[3,15,165,1815]
# A prime lag can also be an old prime's first lifted period.
got=None
for a in range(1,30):
    for q in [3,5,7,11,13,17,19,23,29,31]:
        for x in range(q*q):
            if (x*(x+a)-x)%q:continue
            y=x
            for j in range(1,q+1):
                y=y*(y+a)%(q*q)
                if y==x:
                    if j>1 and all(j%k for k in range(2,j)):
                        assert q==j or (q-1)%j==0
                        if q!=j and not got:got=(a,q,x,j)
                    break
assert got
print("PASS: periods 3,15,165,1815; auxiliary (a,q,x,prime lift) for x(x+a)",got)
