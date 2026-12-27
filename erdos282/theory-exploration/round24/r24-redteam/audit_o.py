# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Independent integer polynomial specializations for T(T+1), including wild collisions."""
from math import prod
if not __debug__:raise RuntimeError('asserts required')
def val(f,x):
    v=0
    for t in reversed(f):v=v*x+t
    return v
def div(f,g):
    assert g[-1]==1
    r=f[:];out=[0]*(len(f)-len(g)+1)
    for i in reversed(range(len(out))):
        out[i]=r[i+len(g)-1]
        for j,a in enumerate(g):r[i+j]-=out[i]*a
    assert not any(r)
    return out
def iterate(f):
    t=f+[0]*(len(f)-1)
    for i,x in enumerate(f):
        for j,y in enumerate(f):t[i+j]+=x*y
    return t
A={};E={};f=[0,1]
for n in range(1,9):
    f=iterate(f)
    A[n]=f[:];A[n][1]-=1
    assert A[n][:3]==[0,0,n]
    e=A[n][2:]
    for m in E:
        if n%m==0:e=div(e,E[m])
    E[n]=e
wild=tame=exact=odd=0
for p in [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]:
    for z in range(p):
        for n,e in E.items():
            if val(e,z)%p:continue
            m=next(i for i in A if val(A[i],z)%p==0)
            assert n%m==0
            if m==n:
                if z:
                    exact+=1
                    D=val(A[n],z)
                    assert (D//val(e,z))%p
                    parity=0
                    while D%p==0:parity^=1;D//=p
                    odd+=parity
                continue
            mult=1+val([j*x for j,x in enumerate(A[m])][1:],z)
            assert val(div(A[n],A[m]),z)%p==sum(pow(mult,j,p) for j in range(n//m))%p==0
            if mult%p==1:wild+=1
            else:tame+=1
assert min(wild,tame,exact,odd)>0
print('PASS monic exact factors; multiplier one, other collision, exact nonzero, odd valuation',wild,tame,exact,odd)
