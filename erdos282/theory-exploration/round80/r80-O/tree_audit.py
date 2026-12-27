# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent sign-rank check by polynomial expansion over the integers."""
from math import comb,isqrt
from cell_reverse import extract

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

W=extract(840)
TABLE={
 53:[[(-3,[0,3,6,9,8,9,6,3])]],
 56:[[(-3,[3,6,5,6]),(-6,[6,5,6]),(3,[6,5,6,3])]],
 59:[[(-3,[-6,-3]),(6,[-6,-3]),(3,[-3,-6])],[(-3,[3,2,3]),(3,[3,2,3])]],
 61:[[(-1,[0,1,-2,-5,-8,-5,-2,1])]],
 62:[[(1,[0,-3,-6,-9,-6])]]}

def polys(z,A):
    P=[-z,1]
    for y,x in zip(A,A[1:]):
        n=len(P)-1
        D=sum(c*y**(2*k)*(-4*x)**(n-k) for k,c in enumerate(P))
        assert D
        yield D
        Q=[0]*(2*n+1)
        for k,c in enumerate(P):
            for j in range(k+1):
                Q[k+j]+=c*comb(k,j)*y**(k-j)*x**(n-k)
        assert Q[-1]==1
        P=Q

def rank(L):
    D=[r for z,a in L for r in polys(z,a)]
    rows={}
    for p in range(17,1000,2):
        if any(p%i==0 for i in range(3,isqrt(p)+1,2)):continue
        if any(x%p==0 for x in D):continue
        v=sum(1<<i for i,x in enumerate(D) if pow(x,(p-1)//2,p)==p-1)
        while v:
            i=v.bit_length()
            if i not in rows:
                rows[i]=v
                break
            v^=rows[i]
        if len(rows)==len(D):
            return len(D),p
    raise AssertionError((L,D))

def ok(w,i,L):
    h=w[i]
    stack=[(h-w[i+1],i)]
    found=set()
    while stack:
        b,j=stack.pop()
        hits=[k for k,(z,a) in enumerate(L) if z==b and
              [v-h for v in w[j-len(a)+1:j+1]][::-1]==a]
        if hits:
            assert len(hits)==1
            found.add(hits[0])
            continue
        y=w[j]-h;x=w[j-1]-h
        disc=y*y+4*x*b
        assert j>0 and x and disc>0 and isqrt(disc)**2==disc
        roots={u for u in range(-100,101) if u*(u+y)==x*b}
        assert len(roots)==2
        stack.extend((u,j-1) for u in roots)
    assert len(found)==len(L)

def run():
    w=W[0]+W[0][1:]+(56,)
    for h,sets in TABLE.items():
        for pos,L in zip({53:[16],56:[15],59:[10,14],61:[12],62:[11]}[h],sets):
            assert w[pos]==h
            ok(w,pos,L)
        print(h,"rank,last prime",rank(sum(sets,[])))
    for label,times in enumerate(([3,4,6,7,8],[3,4,5,6,8],[3,4,5,6,7,8],
                                   [3,4,6,7,8],[3,4,6,7,8]),1):
        w=W[label]+(56,)
        assert len(set(w[i] for i in times))==len(times)
        for i in times:
            A=[s-w[i] for s in reversed(w[i-3:i+1])]
            assert all(A[1:]) and rank([(w[i]-w[i+1],A)])[0]==3
    print("all nonzero words pass depth-3 rank check")

if __name__=="__main__":
    run()
