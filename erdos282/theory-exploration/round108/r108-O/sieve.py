# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Construct an ordinary counterexample if all locally returned balls close."""
from walk import walks,patterns
from build import factor, smooth, find
from functools import lru_cache
from math import gcd,prod
from itertools import combinations
from collections import Counter

def primes(B):
    A=bytearray([1])*(B+1);A[0]=A[1]=0
    for p in range(2,B+1):
        if A[p]:
            yield p
            A[p*p:B+1:p]=bytes(max(0,(B-p*p)//p+1))
def odd_ok(A,p,g=1):
    n=len(A);inv2=(p+1)//2
    for i in range(n):
        if A[i]%p:continue
        if A[(i+1)%n]%p==0 or pow(-A[i-1]*A[(i+1)%n]*(g if i in (0,n-1) else 1),(p-1)//2,p)!=1:return False
    for i in range(n):
        if not A[i]%p or not A[(i+1)%n]%p:continue
        b=(-A[(i+1)%n]*inv2*(g if i==n-1 else 1))%p
        for k in range(n):
            j=(i+k)%n;q=g if j==n-1 else 1;z=A[(j+1)%n]*q
            if not A[j]%p:
                if (b+z)%p==0:return True
                break
            b=b*(b+z)*pow(A[j]*q,-1,p)%p
            if not b:break
    return False

def rare(D,G=1):
    # Over a regular root D_i=0, begin at each critical residue and ask for the next hit.
    n=len(D);R=prod(d for d in D if d)
    for i in range(n):
        if D[i]*D[(i+1)%n]==0:continue
        a,b=-D[(i+1)%n]*(G if i==n-1 else 1),2
        for k in range(n):
            j=(i+k)%n;q=G if j==n-1 else 1;z=D[(j+1)%n]*q
            if not D[j]:
                R*=a+z*b
                break
            a,b=a*(a+z*b),b*b*D[j]*q
            g=gcd(a,b);a//=g;b//=g
            if not a:break
    return R
def search(B,odd,mode=8,m=5,cap=9,verbose=0,g=1):
    P=list(primes(B))[1:];M=prod(P);stats=Counter()
    @lru_cache(None)
    def supp(D,content):
        R=rare(D,g)
        if not R:return None
        S=(set(factor(content))|set(factor(g)))-{2}
        G=gcd(M,R)
        for p in P:
            if G%p==0:
                if g%p and odd_ok(D,p,g):S.add(p)
                G//=p
            if G==1:break
        return tuple(sorted(S))
    @lru_cache(None)
    def values(S,par):
        if S is None:return None
        return [w for w in smooth(B,([2] if not par else [])+list(S)) if w>1 and w%2==par]
    if mode==8:
        F=((A,K,l,h) for K in walks(8) for A,l,h in patterns(K,odd))
    else:
        from excursion import family,six,walk
        R=sorted(set(filter(None,(walk(a,g) for a in six(m,g)))))
        F=(x for M in R if M[0]<=cap for x in family(M,odd,g))
    for A,K,l,h in F:
        n=len(A)
        stats['patterns']+=1
        if any(gcd(K[j],A[j],K[j-1],A[j-1]) not in (1,g) for j in range(n)):continue
        # Dyadic filter on (X,U) modulo eight.
        allowed=set()
        for x in range(odd,8,2):
            for y in range(8):
                V=[a*x+b*y for a,b in zip(A,K)]
                if V[1]%2!=odd and all((V[i+1-n]*V[i-1]*(g if i in (0,n-1) else 1)+1)%gcd(2*v,8)==0 for i,v in enumerate(V) if v%2==0):
                    allowed.add((x,y))
        if not allowed:continue
        stats['dyadic']+=1
        T={}
        for i in range(1,n):
            c=gcd(A[i],K[i]);D=tuple((a*K[i]-b*A[i])//c for a,b in zip(A,K))
            S=supp(D,c)
            vals=values(S,(odd+i)%2)
            if vals is None:continue
            if not vals:break
            T[i]=vals
        else:
            J=[(len(T[i])*len(T[j]),i,j,A[i]*K[j]-A[j]*K[i]) for i,j in combinations(T,2) if A[i]*K[j]!=A[j]*K[i]]
            if not J:
                stats['skip']+=1;continue
            cost,i,j,det=min(J)
            stats['pairs']+=cost
            W={k:set(v) for k,v in T.items() if k not in (i,j)}
            for u in T[i]:
                for v in T[j]:
                    X=u*K[j]-v*K[i];Y=A[i]*v-A[j]*u
                    if X%det or Y%det:continue
                    x=X//det;y=Y//det;u1=A[1]*x+K[1]*y
                    if not(1<x<=B and 1<u1<=B and (x%8,y%8) in allowed):continue
                    if not(l.numerator*x<l.denominator*y and y*h.denominator<h.numerator*x):continue
                    if not all(A[k]*x+K[k]*y in W[k] for k in W):continue
                    H=tuple(a*x+b*y for a,b in zip(A,K))
                    if max(H)>B or min(H)<=1:continue
                    # Restrict to one fee g, inactive fee primes.
                    J=tuple(w//gcd(w,g) for w in H)
                    if min(J)<=1 or gcd(H[0],g)!=1 or any(gcd(J[k-1],w)!=1 or gcd(w,g)!=1 for k,w in enumerate(J)):continue
                    if any(H[k]//J[k] not in (1,g) or k and H[k]//J[k]<H[k-1]//J[k-1] for k in range(n)):continue
                    stats['integer']+=1
                    Q=set().union(*(factor(w) for w in J))-{2}
                    if not all(odd_ok(H,p,g) for p in Q):continue
                    stats['odd']+=1
                    if verbose:print('partial',H,{p:find(H,p,6,g) is not None for p in Q},flush=True)
                    if all(find(H,p,6,g) for p in Q):
                        print('all odd balls!',H,flush=True);stats['balls']+=1
    print(B,odd,stats,supp.cache_info())
if __name__=='__main__':
    import sys
    search(*map(int,sys.argv[1:]))
