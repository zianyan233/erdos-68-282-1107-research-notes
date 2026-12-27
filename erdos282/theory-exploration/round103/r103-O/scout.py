# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
from itertools import *
from math import prod,gcd
from collections import *
def scc(g):
    n=0
    low,idx,stack,live={},{},[],set()
    def f(x):
        nonlocal n
        low[x]=idx[x]=n
        n+=1
        stack.append(x);live.add(x)
        for y in g[x]:
            if y not in idx:
                yield from f(y)
                low[x]=min(low[x],low[y])
            elif y in live: low[x]=min(low[x],idx[y])
        if low[x]==idx[x]:
            p=stack.index(x)
            if p+1<len(stack) or x in g[x]: yield tuple(stack[p:])
            live.difference_update(stack[p:])
            del stack[p:]
    for x in g:
        if x not in idx: yield from f(x)
def split(r,S):
    y=1
    for p in (2,*S):
        while not r%p:r//=p;y*=p
    return y,r
def fast(S,e2=1,odds=1):
    D=[2**i*prod(p**j for p,j in zip(S,l)) for i in range(e2+1) for l in product(range(odds+1),repeat=len(S))]
    D=set(D)-{1}
    R=defaultdict(list)
    for x in D:
        for r in range(1+x%2,2*x,2):
            if gcd(x,r)>1:continue
            y,g=split(r,S)
            if y in D:R[x].append((x,r,y,g))
    G={}
    for x,L in R.items():
        for t in L:
            x,r,y,g=t;G[t]=[]
            for u in R.get(y,[]):
                _,s,z,h=u
                k=-x*g*s
                if not y%2 and (k-1)%gcd(2*y,8):continue
                if all(y%p or pow(k,p//2,p)==1 for p in S):G[t].append(u)
    out=[]
    for C in scc(G):
        if all(any(x%p==0 for x,*_ in C) for p in S):
            L=set(C);m=min(t[0] for t in L)
            out.append((m,max(t[0] for t in L),len(C),sum(len(set(G[t])&L) for t in C)))
    return len(D),len(G),out
if __name__=='__main__':
    for S in combinations((3,5,7,11,13,17,19),4):print(S,fast(S))

def make(S,N,e2=1,odds=1,forced=None):
    D=set()
    for x in range(2,N+1):
        if x%(1<<(e2+1))==0 or any(x%p**(odds+1)==0 for p in S): continue
        if split(x,S)[1]==1:D.add(x)
    R=defaultdict(list)
    for x in D:
        for r in range(1+x%2,2*x,2):
            if gcd(x,r)>1:continue
            y,g=split(r,S)
            if y in D:R[x].append((x,r,y,g))
    G={}
    for x,L in R.items():
        for t in L:
            x,r,y,g=t;G[t]=set()
            for u in R.get(y,[]):
                _,s,z,h=u
                k=-x*g*s
                if not y%2 and (k-1)%gcd(2*y,8):continue
                if all(y%p or pow(k,p//2,p)==1 for p in S):G[t].add(u)
    return G

def crop(g,C): return {x:g[x]&C for x in C}
def supp(g,S):return [p for p in S if any(x%p==0 for x,*_ in g)]
def plift(g,p,n=1):
    M=p**n
    def res(t):
        x,r,y,h=t
        if x%p==0: return {z for z in range(-r%gcd(x,M),M,gcd(x,M)) if z%p}
        return {z for z in range(1,M) if z%p and (z+r)%p}
    rs={t:res(t) for t in g}
    out={}
    for t in g:
        x,r,y,h=t
        q=gcd(x,M)
        for a in rs[t]:
            B=(a*(a+r)//q)*pow(x*h//q,-1,M//q)%(M//q)
            poss=set(range(B,M,M//q))
            out[t,a]={(u,b) for u in g[t] for b in (rs[u]&poss)}
    return out
def fprune(g,S,crit=False,exact=False):
    for C in scc(g):
        k=crop(g,set(C))
        P=supp(k,S)
        if exact and len(P)<len(S): continue
        for p in P:
            L=plift(k,p)
            gs=[]
            for D in scc(L):
                D=set(D)
                if crit and not any((2*a+t[1])%p==0 for t,a in D):continue
                J={t:set() for t,a in D}
                if not any(t[0]%p==0 for t in J):continue
                for i in D:
                    J[i[0]].update(u for u,b in (L[i]&D))
                if len(supp(J,S))==len(P):gs.append(J)
            if not any(J==k for J in gs):
                for J in gs:yield from fprune(J,P,crit,True)
                break
        else:yield k
def joint(g,P):
    def rs(t,p):
        x,r,y,h=t
        if x%p==0:return {-r%p}
        return {z for z in range(1,p) if (z+r)%p}
    def dig(t,I,p):
        x,r,y,h=t
        if x%p==0:return set(range(1,p))
        return {I*(I+r)*pow(x*h,-1,p)%p}
    states={(t,p):rs(t,p) for t in g for p in P}
    out={}
    for t in g:
        for a in product(*(states[t,p] for p in P)):
            d={p:dig(t,i,p) for p,i in zip(P,a)}
            out[t,a]={(u,b) for u in g[t] for b in product(*(states[u,p]&d[p] for p in P))}
    return out
def liftsteps(g,S,tests):
    for P in tests:
        L=joint(g,P)
        gs=[]
        for D in scc(L):
            D=set(D)
            J={t:set() for t,a in D}
            if len(supp(J,S))!=len(S):continue
            if any(not any((2*a[i]+t[1])%p==0 for t,a in D) for i,p in enumerate(P)): continue
            for i in D:J[i[0]].update(u for u,b in L[i]&D)
            gs.append(J)
        if not any(J==g for J in gs):
            if not gs: print('none',P);return
            for j in gs:
                print('shrink',P,len(j),sum(map(len,j.values())))
                yield from liftsteps(j,S,tests)
            return
    yield g
