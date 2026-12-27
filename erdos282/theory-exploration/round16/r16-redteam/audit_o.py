# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent backward enumeration, raw modular identities and phase checks."""
from math import isqrt
if not __debug__:raise RuntimeError('assertions required')
A=(16,11,8,13,8,11,16,13)
def half(x,j,m):
    for i in range(j,j+3):
        x=x*(x+A[i+1])*pow(A[i],-1,m)%m
    return x*(x+A[(j+4)%8])%m
def invert(j,y,d,r):
    m=13
    while m<13**d:
        m*=13
        z=[i for i in range(r,m,m//13) if half(i,j,m)==13*y%m]
        assert len(z)==1
        r=z[0]
    return r
def six():
    vals=[0]
    for i in reversed(range(6)):
        vals=[invert(i%2*4,y,6-i,r) for r in ((4,11) if i%2 else (6,9)) for y in vals]
    assert len(set(vals))==64
    return vals
def graph():
    b=six()
    # Compare stripped digits by membership in the 12 lifted roots of unity.
    R=[1]
    roots={1:range(1,13)}
    for d in range(2,6):
        m=13**d
        roots[d]=[x for y in roots[d-1] for x in range(y,m,m//13) if pow(x,12,m)==1]
        assert len(roots[d])==12
    def code(v):
        d=6
        while d and v%13==0:v//=13;d-=1
        return v,min(d,5)
    arcs=[]
    for a,x in enumerate(b):
        for c in range((a%16)*4,(a%16)*4+4):
            u,j=code(x+b[c]+11)
            for v,y in enumerate(b):
                z,k=code(x+y+11);d=min(j,k)
                if d==0 or any((u-r*z)%13**d==0 for r in roots[d]):
                    arcs.append((a*16+v//4,c*16+v%16))
    assert len(arcs)==len(set(arcs))==1460
    # Independent reachability of paths of exactly 2 edges in each direction.
    heads=tails=set(range(1024))
    for i in range(2):
        heads={e for s,e in arcs if s in heads}
        tails={s for s,e in arcs if e in tails}
    middles=[(s,t) for s,t in arcs if s in heads and t in tails]
    assert len(middles)==256 and all(s%16==s//16%16 and t%16==t//16%16 for s,t in middles)
    print("PASS: backwards 64 residues; roots-of-unity test 1460 arcs; exact five-test centers",len(middles))
def lap(x,m):
    for i in range(8):
        x=x*(x+A[(i+1)%8])*pow(A[i],-1,m)%m
    return x
def periods():
    old=new=0;ex=None
    for q in range(3,128,2):
        if any(q%d==0 for d in range(2,isqrt(q)+1)) or q in (11,13):continue
        m=q**4
        for x in range(q):
            z=-x-11
            y=lap(z,m)
            assert y==lap(x,m)
            D=(y-z)%m
            for n in range(1,max(140,q+2)+1):
                if n>1 and all(n%d for d in range(2,isqrt(n)+1)):
                    w=(y-z)%m
                    if D%q==0:
                        if n>q:
                            assert all((w%q**e==0)==(D%q**e==0) for e in range(1,5))
                            old+=1
                        elif D%q**2 and w%q**2==0:ex=(q,x,n)
                    elif w%q==0:
                        assert q>=n
                        if (2*x+11)%q:
                            assert (y-x)%q
                            X=x;seen={}
                            for i in range(8*n+2):
                                key=(i%8,X)
                                if key in seen:
                                    assert seen[key]==1 and i==8*n+1
                                    break
                                seen[key]=i
                                X=X*(X+A[(i+1)%8])*pow(A[i%8],-1,q)%q
                            else:raise AssertionError
                            new+=1
                y=lap(y,m)
    assert old and new and ex
    print("PASS: old factors at precision four:",old,"new entry checks:",new,"small lag extra valuation (q,x,p):",ex)
def capture():
    # Evaluate the polynomial on the captured disk modulo 13^5 until it returns.
    m=13**5
    for h in range(13):
        v=13*h;x=v
        for j in range(1,13**5+1):
            for i in range(8):
                r=A[(i+1)%8]
                c=A[i] if r==13 else 13*A[i]*pow(r,-1,m)
                x=(x+c*x*x)%m
            if x==v:break
        assert x==v and 13**5%j==0
    print("PASS: captured disk samples (not a test of all integers)")
if __name__=='__main__':graph();periods();capture()
