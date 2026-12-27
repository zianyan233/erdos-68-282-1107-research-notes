# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Independent finite check by lifts, without hard-coded secant signs."""
from itertools import product
if not __debug__:raise RuntimeError()
heads=[8,11,16,13,16,11,8,13]*3
def lap(p,j,x):
    for r in range(j,j+3):
        x=x*(x+heads[r+1])*pow(heads[r],-1,p*p)%(p*p)
        assert x%p
    assert heads[j+3]==p and (x+heads[j+4])%p==0
    return (x*(x+heads[j+4])//p)%p
def graph(p,j):
    R={}
    for a in range(1,p):
        try:L=[lap(p,j,a+p*t) for t in range(p)]
        except AssertionError:continue
        if len(set(L))<p:
            assert (p,j,a,set(L).__repr__())==(11,6,10,'{7}')
            continue
        slope=(L[1]-L[0])%p
        assert all((v-L[0]-slope*t)%p==0 for t,v in enumerate(L))
        R[a]=slope
    return R
A=graph(11,6);B=graph(11,2)
assert 7 not in B
# If x,y differ by reflection, test all first post-reflection branches.
# For the t=2 mismatch, form the second lift of both reflected rows.
def obs(x,z,y,w):
    if (x+y+13)%11:return {(x+y+13)%11}
    if z==w:return set(range(1,11))
    ans=set()
    for u,v in product(B,repeat=2):
        if u!=v:
            for a in (x+11*i for i in range(11)):
                if lap(11,6,a)!=u:continue
                for b in (y+11*i for i in range(11)):
                    if lap(11,6,b)==v:ans.add((a+b+13)//11%11)
        else:
            def lift(x,z):
                for i in range(121):
                    a=x+11*i
                    h=a
                    for j in range(6,9):
                        h=h*(h+heads[j+1])*pow(heads[j],-1,1331)%1331
                    r=h*(h+heads[10])//11%121
                    if r%11==u and lap(11,2,r)==z:return a
                raise AssertionError()
            ans.add((lift(x,z)+lift(y,w)+13)//121%11)
    assert 0 not in ans
    return ans
C={(x,z,y,w):obs(x,z,y,w) for x,z,y,w in product(A,repeat=4)}
def check(w):
    for t in (1,2,3,4):
        for i in range(t,9-t):
            if not (C[w[i],w[i+1],w[i-t],w[i-t+1]] & C[w[i],w[i+1],w[i+t],w[i+t+1]]):return False
    return True
def headzero(x):
    for j in (6,7):x=x*(x+heads[j+1])*pow(heads[j],-1,11)%11
    return x
patterns=set();count=0
for w in product(A,repeat=10):
    if not check(w):continue
    count+=1
    y=tuple(map(headzero,w[:-1]))
    assert y[2:]==y[:-2]
    patterns.add(y)
assert count>0 and len(patterns)==4
print('PASS exhaustive reflection, exact lift survivors',count,'patterns',len(patterns))
for j in (0,4):
    R=[graph(13,(j+4*i)%8) for i in range(13)]
    u,v=R[0]
    eq={(2*t+11)%13 for t in (u,v)}
    allowed=[]
    # Common symbols in the intervening rows may choose either slope.
    coeff=set(R[0].values())
    for k in range(1,13):
        hit=False
        for x,y in product(R[k],repeat=2):
            if x==y:continue
            for m in coeff:
                if (x-y)*pow(m,-1,13)%13 in eq:hit=True
        if hit:allowed.append(k)
        coeff={a*b%13 for a in coeff for b in R[k].values()}
    assert allowed==([11,12] if j==0 else [1,12])
    print('PASS angular collision lags',j,allowed)
