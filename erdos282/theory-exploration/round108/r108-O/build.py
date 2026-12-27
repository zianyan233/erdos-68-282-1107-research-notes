# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Search for a genuine returned ball at every active odd prime. No inference from a miss."""
from math import gcd, isqrt
from fractions import Fraction as F
def factor(x):
    p=2;out={}
    while p*p<=x:
        while x%p==0:
            x//=p;out[p]=out.get(p,0)+1
        p+=1 if p==2 else 2
    if x>1:out[x]=1
    return out
def defects(u,v,w,G=1):
    return (v*v*(v*v-4*u*w)**2+256*G*u**5*w,w**3+16*G*u*v*v)
def ball(A,p,k,mod,G=1):
    n=len(A);r=-A[(k+1)%n]*(G if k==n-1 else 1)
    if p==2:return None
    b=r*pow(2,-1,mod)%mod;orig=b;h=mod
    path=[]
    for i in range(n):
        j=(i+k)%n;L=G if j==n-1 else 1
        x=A[j]*L;y=A[(j+1)%n]*L;g=gcd(h,x)
        path.append((b,h))
        if b%p==0 or (b+y)%g:return None
        q=x
        while q%p==0:q//=p
        ph=h*gcd(h,2*b+y)
        if (x//q)>=ph:return None
        if (b+y)%(x//q):return None
        h=ph//(x//q)
        b=b*((b+y)//(x//q))*pow(q,-1,h)%h
    if h>=mod and (b-orig)%mod==0:return path
def find(A,p,depth=3,G=1):
    for k in range(len(A)):
        if A[k]%p and A[(k+1)%len(A)]%p:
            for l in range(1,depth+1):
                B=ball(A,p,k,p**l,G)
                if B:return k,l,B
def small(A):
    x,u,v,w=A
    if not all(1<r<2*s and gcd(r,s)==1 for s,r in zip(A,A[1:]+A[:1])):return False
    if x%2==u%2 or v%2==w%2 or u%2==v%2 or x%2==w%2:return False
    # check essential squares modulo 8 or 4
    for i,a in enumerate(A):
        if a%2==0 and (A[i-1]*A[(i+1)%len(A)]+1)%gcd(8,2*a):return False
    return True
def smooth(B,P):
    T=[1]
    for p in sorted(set(P)):
        for x in T:
            if x*p<=B:T.append(x*p)
    return sorted(T)
def gen(m,B):
    # Heads X,U,V=2U-X,W=mX-U with X stable on odd primes. Odd overlap of U,W cannot pay.
    sets=[]
    for u,v,w in [(-1,m,1),(2*m-1,2,1),(1,m,2*m-1)]:
        H=defects(u,v,w)
        S={2}
        for d in H:
            if d:S.update(factor(abs(d)))
        sets.append(S)
    # m=2, k=1 defect at U=0; first-order obstruction checked separately.
    T=[smooth(B,S) for S in sets]
    print(m,sets,list(map(len,T)))
    vv=set(T[1])
    for u in T[0]:
        for w in T[2]:
            if (u+w)%m or gcd(u,w)%2 and gcd(u,w)>1:continue
            x=(u+w)//m;v=2*u-x
            if v not in vv:continue
            A=(x,u,v,w)
            if small(A):yield A
if __name__=='__main__':
    for m in range(1,9):
        for A in gen(m,10**8):
            P=set().union(*(set(factor(x)) for x in A))-{2}
            if all(find(A,p,5) for p in P):
                print('all odd',A,{p:find(A,p,5) for p in P})
