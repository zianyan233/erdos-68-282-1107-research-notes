# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent rational elimination and small-model negative controls."""
from fractions import Fraction as Q
from math import isqrt,gcd,prod
if not __debug__:raise RuntimeError("assertions required")
# An inequality is (constant,r_i,a_i,a_{i+1},a_{i+2},H_i,theta) dot (1,...) >= 0.
def infeasible(rows):
    rows=[tuple(map(Q,r)) for r in rows]
    while len(rows[0])>1:
        def cost(k):return sum(x[k]>0 for x in rows)*sum(x[k]<0 for x in rows)
        k=min(range(1,len(rows[0])),key=cost)
        def drop(x):return x[:k]+x[k+1:]
        new={drop(x) for x in rows if not x[k]}
        for x in rows:
            if x[k]<=0:continue
            for y in rows:
                if y[k]<0:new.add(drop(tuple(a/x[k]-b/y[k] for a,b in zip(x,y))))
        if not new:return False
        rows=list(new)
    return any(x[0]<0 for x in rows)
def capacity():
    # Test relaxed versions: multiply the tiny 2e errors by 5*10^9.
    eps=Q(1,10**6);D=Q(1,100)
    H=(3+9*D,-1,0,0,0,3,0)
    A=(2*eps,-1,2,0,0,0,0)
    B=(2*eps,-1,-1,2,0,0,0)
    C=(2*eps,-1,-1,-1,2,0,0)
    nonchange=[(-16,1,0,0,0,0,0),H,A,B,(D,1,0,-1,0,-1,0)]
    assert infeasible(nonchange)
    base=[(-24,1,0,0,0,0,0),H,A,B,C,(1+2*D,0,1,-1,0,1,0),(D,1,-1,1,-1,-1,1)]
    # Reject small overlap and the smaller odd multiple independently.
    assert infeasible(base+[(Q(1,10000),0,0,0,0,0,-1)])
    assert infeasible(base+[(eps,0,2,0,-1,0,-1)])
    good=base+[(eps,0,-2,0,1,0,-1)]
    assert infeasible(good+[(-1-4*D,-1,2,0,0,0,0)])
    assert infeasible(good+[(1+4*D,1,1,-2,0,0,0)])
    assert not infeasible(good) # need the second start!
    print("PASS: 5 relaxed contradictions; dropping the second bound leaves a feasible system")
def negatives():
    found={}
    for m in range(8,260):
        for v in range(1,(m*m-1)//49+1):
            u=Q(v,m*m);m0=m;w=[]
            for j in range(6):
                z=isqrt(u.denominator//u.numerator)
                if z*z*u==1:break
                n=z+1;g=gcd(n,m0)
                c=m0*m0*u;assert c.denominator==1
                w.append((m0,int(c),m0//g,n//g))
                m0=m0*n//g;u-=Q(1,n*n)
            def eq(x,y):
                a=x[1]*y[1];return isqrt(a)**2==a
            for j,x in enumerate(w[:-1]):
                if eq(x,w[j+1]):continue
                pre=[y for y in w[:j] if eq(y,x)]
                if x[2]*prod(y[3] for y in pre)>x[0]:
                    found.setdefault('false raw disjoint charge',(m,v,j,w[:j+2]))
                if any(gcd(y[3],x[2])>1 for y in pre):
                    found.setdefault('false exact directional coprimality',(m,v,j,w[:j+2]))
            if len(found)==2:
                for k,(a,b,j,w) in found.items():print(k,': seed',a,b,'later change',j,'lifts',[y[1] for y in w])
                return
    raise AssertionError(found)
if __name__=='__main__':capacity();negatives()
