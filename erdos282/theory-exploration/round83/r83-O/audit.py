# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent rational endpoint partition; edges are overapproximations.
The central D is fixed, divisible by four, and 1 modulo three.  No cap on D.
"""
from fractions import Fraction as F
from itertools import product
from collections import Counter
from inverse import witness

def mod8(x):
    return x.numerator*pow(x.denominator,-1,8)%8

def edges():
    """Enumerate all possible endpoint labels with normalized value X0/z=3^a.
    a in [-4,4] more than covers X0/D in (1/6,2), z/D in (1/2,3/2).
    """
    for a,s in product(range(-4,5),range(-1,2)):
        u=F(3)**a;v=u*F(3)**s
        for g,h in product(range(1,12,2),repeat=2):
            if h%3==0 or (g%3==0 and g!=9):continue
            # At net exponent +1 the mandatory first and last intermediate
            # even heads are 2 modulo 3. Test the square condition directly.
            if s==1 and any((-2*(j if j!=9 else 1))%3!=1 for j in (g,h)):continue
            lo,hi=F(h,2)/v,2/(u*g)
            if hi<=lo:continue
            yield lo,hi,mod8(g*u),mod8(h*v),g==9

def trial(t,zout,Q,q1,enforce):
    # Required product 7 across each D. State: preceding incident contact,
    # possible debt at 3. For the single Q head retain every placement and
    # allow the placement to change between visits, even if size forbids it.
    E=[(a,b,pay) for lo,hi,a,b,pay in ALL if lo<t<hi]
    start={(1,False),(1,True)};todo=list(start)
    while todo:
        c,debt=todo.pop()
        if c*zout%8==7 and (not debt or not enforce):return True
        more=set()
        for a,b,pay in E:
            if a*c%8!=7:continue
            if enforce and debt!=pay:continue
            more.update(((b,False),(b,True)))
        for g,h in ((1,1),(3,1),(1,3)):
            if c*g*Q%8!=7:continue
            new=h*Q%8
            more.add((new,True))
            if not enforce or (not debt and not q1 and g*h==1):
                more.add((new,False))
        todo.extend(more-start);start|=more
    return False

def audit():
    # Test each threshold as well as all open cells (strict endpoint inequalities).
    for lo,hi,out,bits in ((F(1,2),F(2,3),3,(0,1)),(F(2,3),F(3,2),1,(1,))):
        P=sorted({lo,hi}|{x for row in ALL for x in row[:2] if lo<x<hi})
        T=P[1:-1]+[(a+b)/2 for a,b in zip(P,P[1:])]
        stat=Counter()
        for t,q,Q in product(T,bits,(1,3,5,7)):
            a=trial(t,out,Q,q,False);b=trial(t,out,Q,q,True)
            stat[a,b]+=1
            assert not b
        print("same" if out==1 else "different","samples",len(T),
              "cases",sum(stat.values()),"pass ignoring debt",stat[True,False],
              "pass with debt",stat[True,True])
        assert stat[True,False]>0

def replay():
    b=1281647;A=F(64,b);xs=[A.numerator]
    for k in range(4):
        n=(A.denominator+A.numerator-1)//A.numerator
        if not n%2:n+=1
        assert F(1,n)<=A<F(1,n-2)
        A-=F(1,n)
        xs.append(A.numerator)
    assert xs==[64,81,158,243,256]
    print("ordinary",b,xs)
    second=witness(xs,(2,3,79),False)
    assert second==81605425007
    print("independent CRT replay",second)
    P=(128,243,256,229,256,243,458,729,1024)
    for x,y,z in zip(P,P[1:],P[2:]):
        assert y<2*x and z<2*y
        assert any((x*n*n+z)%(2*y)==0 for n in range(1,2*y,2))
    assert {v*(v+1)*(v*(v+1)+1)%3 for v in range(3)}=={0}
    print("false three-level candidate passes each turn; killed by 3")

if __name__=="__main__":
    if not __debug__:raise SystemExit("assertions required")
    ALL=list(edges())
    audit();replay()
