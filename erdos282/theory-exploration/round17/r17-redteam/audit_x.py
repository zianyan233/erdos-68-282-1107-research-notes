# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Fourier-Motzkin red team. Expressions denote affine forms required >=0."""
from fractions import Fraction as F
from itertools import product
if not __debug__:raise RuntimeError("assertions required")
class Form(tuple):
    def __add__(x,y):
        if not isinstance(y,Form):y=one*y
        return Form(a+b for a,b in zip(x,y))
    __radd__=__add__
    def __neg__(x):return x*(-1)
    def __sub__(x,y):return x+(-y)
    def __rsub__(x,y):return (-x)+y
    def __mul__(x,a):return Form(b*a for b in x)
    __rmul__=__mul__
    def __truediv__(x,a):return x*F(1,a)
one,x,y,z,w,d,h,b,hist=[Form(F(i==j) for i in range(9)) for j in range(9)]
E=F(1,200)
def infeasible(terms):
    rows=set(terms)
    while rows:
        if any(r[0]<0 and not any(r[1:]) for r in rows):return True
        if len(next(iter(rows)))==1:return False
        k=min(range(1,len(next(iter(rows)))),key=lambda j:sum(r[j]>0 for r in rows)*sum(r[j]<0 for r in rows))
        pos,neg,out=[],[],set()
        for r in rows:
            v=Form(r[:k]+r[k+1:])
            if not r[k]:out.add(v)
            elif r[k]>0:pos.append(v/r[k])
            else:neg.append(v/(-r[k]))
        for p in pos:
            for n in neg:out.add(p+n)
        rows=out
    return False
def proof():
    growth=[2*x-1,2*y-1-x,2*z-1-x-y,2*w-1-x-y-z]
    # h,b represent the earlier old source-specific purchases in a run.
    # Use largest permitted intersections in each of four independent cases.
    for a,c in product((1,3),repeat=2):
        r=1-h-b
        S=growth+[h,b,r,3*d-r,1+E-d-h-x,1+x+E-d-b-y,
              1+y-x-d-h+x/a+E-z,1+x+z-y-d-b+y/c+E-w,
              w-3*z+1-x+y-2*h+2*E]
        if a==1:S+=[z-3*x]
        if c==1:S+=[w-3*y]
        assert infeasible(S+[-h,-b])
        assert infeasible(S+[2-3*r])
    print('PASS: 8 long-run contradictions, rational projection')
    T=growth+[3*d-1,1-d+E-x,1+x-d+E-y,1+x+z-y-d+E-w]
    def three(t):return T+[1+y-x-d+t+E-z,1+y-d+t+E-w]
    assert infeasible(three(x/3))
    large=three(x)+[z-3*x]
    assert infeasible(large)
    assert not infeasible(three(x))
    # Relax the shared history charge that ruled out a three-step run.
    assert not infeasible(large[:-3]+large[-2:])
    print('PASS: both three-step ratios excluded; deleting the history bound admits a solution')
def wordcheck():
    # Traverse by letters. Quotient out renaming by fixing first pair 01.
    # Do not charge the first or (unfinished) last run.
    W=[((0,1),[1])]
    for size in range(2,35):
        new=[]
        for w,R in W:
            for a in range(3):
                if w[-1]==a:continue
                if a==w[-2]:
                    ext=R[:-1]+[R[-1]+1]
                else:
                    if len(R)>=2:
                        m=R[-1]
                        if m!=2:continue
                    ext=R+[1]
                if ext[-1]>12:continue
                v=w+(a,)
                if len(v)>=10 and v[-10:]==(v[-10:-6]*3)[:10] and len(set(v[-10:-6]))==3 and v[-10]==v[-8]:continue
                new.append((v,ext))
        W=new
        if not W:break
    assert not W
    print('PASS: exhaustive normalized letter search exhausted at edge',size)
if __name__=='__main__':proof();wordcheck()
