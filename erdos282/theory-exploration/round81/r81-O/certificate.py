# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""R81 exact projections and critical tests. Python >= 3.9, no -O."""
import sys
from collections import defaultdict
from math import gcd,prod
from functools import lru_cache

sys.setrecursionlimit(100000)

def heads(N,S):
    H=[1]
    for p in (2,)+S:
        for x in H[:]:
            y=x*p
            while y<=N:
                H.append(y)
                y*=p
    return sorted(set(H)-{1})

def square(n,x,S):
    if x%2==0 and n%gcd(2*x,8)!=1:return False
    return all(x%p!=0 or pow(n,(p-1)//2,p)==1 for p in S)

def components(E):
    stack=[];on=set()
    ix={};low={};out=[]
    def visit(x):
        ix[x]=low[x]=len(ix)
        stack.append(x);on.add(x)
        for y in E.get(x,()):
            if y not in ix:
                visit(y);low[x]=min(low[x],low[y])
            elif y in on:low[x]=min(low[x],ix[y])
        if ix[x]==low[x]:
            A=set()
            while True:
                y=stack.pop();on.remove(y);A.add(y)
                if x==y:break
            if len(A)>1 or x in E.get(x,()):out.append(A)
    for x in E:
        if x not in ix:visit(x)
    return out

def induce(E,X):
    return {v:E[v]&X for v in X}

@lru_cache(None)
def options(e,p,m):
    x,y,g=e;r=g*y
    h=gcd(x,m)
    K=m//h
    z=pow(g*x//h,-1,K)
    d={}
    for b in range((x-r)%gcd(2*x,m),m,gcd(2*x,m)):
        if not b%p:continue
        v=b*((b+r)//h)*z%K
        if K>1 and not v%p:continue
        d[b]=tuple(c for c in range(v,m,K) if c%p)
    return d

@lru_cache(None)
def sf(x):
    d=3
    while d*d<=x:
        if x%(d*d)==0:x//=d*d
        else:d+=2
    return x

@lru_cache(None)
def height(p,N):
    z=1
    while z*p<N:z*=p
    return max(z,p)

@lru_cache(None)
def val(x,p):
    assert x>0
    i=0
    while x%p==0:
        i+=1;x//=p
    return i

@lru_cache(None)
def bridges(N,x,y):
    if (x-y)%2==0 or y>=2*x or gcd(x,y)>1:return ()
    return tuple((x,y,g) for g in range(1,(2*x-1)//y+1,2) if gcd(x,g)==gcd(y,sf(g))==1)

def general(N,S):
    H=heads(N,S)
    V=prod(p for p in S if p*p>=N)
    R=defaultdict(list)
    for x in H:
        for y in H:
            if y>=2*x:break
            R[x].extend(e for e in bridges(N,x,y) if gcd(e[2],V)==1)
    E={}
    for x in H:
        for e in R[x]:
            _,y,g=e
            E[e]={f for f in R[y] if square(-x*sf(g)*sf(f[2])*f[1],y,S)}
    return E

def allsupport(C,S,need):
    heads={v[0][0] for v in C}
    return all(any(x%p==0 for x in heads) for p in S)

@lru_cache(None)
def allowed(e,p,m,lim):
    if p==2:return options(e,p,m)
    x,y,g=e;r=g*y
    out={}
    q=gcd(x*g,m);k=m//q
    z=pow(x*g//q,-1,k)
    h=gcd(x,m)
    for b in range((-r)%h,m,h):
        if lim<=m and not b%lim:continue
        if gcd(b,x,p)>1:continue
        if b:
            if val(g,p)!=min(val(r,p),2*val(b,p)):continue
        elif gcd(g,m*m)!=gcd(r,m*m):
            continue
        if b*(b+r)%q:continue
        c=b*(b+r)//q*z%k
        A=tuple(t for t in range(c,m,k) if (t%lim or lim>m) and gcd(t,y,p)==1)
        if A:out[b]=A
    return out

def active(v,i,p):
    b=v[i+1];_,y,g=v[0]
    return not b or (2*b+y*g)%(p**(1+val(b,p)))==0

def liftall(E,mods,N,S,need,verbose=False):
    V={(e,):{(f,) for f in F} for e,F in E.items()}
    Q=[V]
    for i,(p,m) in enumerate(mods):
        limit=height(p,N)
        nex=[]
        for V in Q:
            G={}
            for v,F in V.items():
                L={u:allowed(u[0],p,m,limit) for u in F}
                for b,Q0 in allowed(v[0],p,m,limit).items():
                    A={u+(c,) for u in F for c in Q0 if c in L[u]}
                    if A:G[v+(b,)]=A
            G={v:{u for u in F if u in G} for v,F in G.items()}
            for C in components(G):
                if not allsupport(C,S,need):continue
                if need and not all(any(active(v,j,q) for v in C) for j,(q,_) in enumerate(mods[:i+1]) if q>2):continue
                nex.append(induce(G,C))
        if verbose:print(p,m,len(Q),[(len(A),len(set(v[0] for v in A))) for A in nex])
        Q=nex
        if not Q:break
    return Q

def iterate(N,S,need,mods):
    E=general(N,S)
    for C in components(E):
        if allsupport(((e,) for e in C),S,need):
            yield induce(E,C)

def reduce(N,S,need,mods,E):
    for M in mods:
        Q=liftall(E,M,N,S,need)
        A={frozenset((e[0],f[0]) for e,F in G.items() for f in F) for G in Q}
        if not A:return
        if max(map(len,A))==sum(map(len,E.values())):continue
        for X in A:
            if any(X<Y for Y in A):continue
            G=defaultdict(set)
            for e,f in X:G[e].add(f)
            yield from reduce(N,S,need,mods,G)
        return
    yield E

def run(N,S,need=True):
    allowed.cache_clear()
    mods=[[(2,8)]]+[[(p,p)] for p in S]+[[(p,height(p,N))] for p in S if p*p<N]+[[(2,64)]]
    return [G for E in iterate(N,S,need,mods) for G in reduce(N,S,need,mods,E)]

def transport(e,M,b,p,base,top,data):
    x,y,g=e;r,Q,U,j,k=data
    if b%base==0 or (b+r-x)%gcd(M,2*x) or gcd(x,b,p)!=1:return
    if j!=min(k,2*val(b%base,p)):return
    s=gcd(2*b+r,M)
    if p==2 and (2*b+r)%(2*M)==M:s*=2
    K=min(top,max(1,M*s//Q))
    if b*(b+r)%min(Q,M*s):return
    c=b*(b+r)//Q*pow(U,-1,K)%K
    if K>=base and c%base==0:return
    for z in range(c,max(base,K),K):
        if z%base:yield max(base,K),z

def project(E,p,N,S,need=True,extra=1):
    base=2 if p==2 else height(p,N)
    top=base*p**extra
    todo=[]
    G={}
    for e in E:
        x,y,g=e
        h=gcd(base,2*x)
        r=g*y
        for b in range((x-r)%h,base,h):
            if b:todo.append((e,base,b))
    data={}
    for e in E:
        x,y,g=e;r=g*y
        q=val(x*g,p)
        data[e]=r,p**q,x*g//p**q,val(g,p),val(r,p)
    while todo:
        v=todo.pop()
        if v in G:continue
        e,M,b=v
        G[v]=set()
        for K,z in transport(e,M,b,p,base,top,data[e]):
            for f in E[e]:
                if (z+f[1]*f[2]-e[1])%gcd(K,2*e[1]):continue
                t=f,K,z
                G[v].add(t)
                if t not in G:todo.append(t)
    S0=set()
    for C in components(G):
        if not allsupport(C,S,need):continue
        if need and p>2 and not any((2*b+e[1]*e[2])%(gcd(b,base)*p)==0 for e,M,b in C):continue
        S0.add(frozenset((v[0],u[0]) for v in C for u in G[v]&C))
    return S0

def refine_more(E,S,N,need=True,extra=1):
    for p in (2,)+S:
        A=project(E,p,N,S,need,extra)
        if not A:return
        if max(map(len,A))==sum(map(len,E.values())):continue
        for X in A:
            if any(X<Y for Y in A):continue
            H=defaultdict(set)
            for e,f in X:H[e].add(f)
            yield from refine_more(H,S,N,need,extra)
        return
    yield E

remain=((3,53,67),(3,89,103),(3,163,173),(67,79,241),(181,193,229))

def pairmods(S):
    return [[(2,2**k),(p,p)] for k in (4,6) for p in S]+[[(3,3),(p,p)] for p in S if p!=3 and 3 in S]

def critical(E,p,start,h):
    M=p**h
    a,b,g=start
    assert (a*b*g)%p
    todo=[(start,-g*b*pow(2,-1,M)%M,M,True)]
    seen=set()
    trace=set();ok=False
    while todo:
        e,v,m,first=todo.pop()
        if (e,v,m,first) in seen:continue
        seen.add((e,v,m,first))
        x,y,d=e
        assert d%p and x%(p*p)
        if not first and not (2*v+d*y)%p:
            trace.add((h-val(m,p),e))
        if not x%p:
            if (v+d*y)%p:continue
            if m==p:
                ok=True
                continue
            m//=p
            V=v*((v+d*y)//p)*pow(x//p*d,-1,m)%m
        else:V=v*(v+d*y)*pow(x*d,-1,m)%m
        if V%p:
            todo.extend((f,V,m,False) for f in E[e])
    return ok,trace,len(seen)

def follow(G,i,p):
    m=p*p
    todo,seen=[],set()
    for v in G:
        if active(v,i,p):
            x,y,g=v[0]
            assert x*y*g%p
            todo.append((v,(-y*g*pow(2,-1,m))%m))
    starts=len(todo)
    while todo:
        v,b=todo.pop()
        if (v,b) in seen:continue
        seen.add((v,b))
        x,y,g=v[0]
        assert b%p==v[i+1]
        if x%p==0:
            assert x%m and (b+g*y)%p==0
            c=b*((b+g*y)//p)*pow(g*(x//p),-1,p)%p
            if any(u[i+1]==c for u in G[v]):return True,starts,len(seen)
        else:
            c=b*(b+g*y)*pow(g*x,-1,m)%m
            todo.extend((u,c) for u in G[v] if c%p==u[i+1])
    return False,starts,len(seen)


def pairs(H,S,N):
    return [F for E in H for F in reduce(N,S,True,pairmods(S),E)]

def last(S,C,N):
    D=pairs(C,S,N)
    assert len(D)==1
    E=D[0]
    print("paired",S,"rows",len(E),"arcs",sum(map(len,E.values())))
    if S in remain[:3]:
        p=S[1]
        expected=(36,72,216)[remain.index(S)],S[2],1
        assert not components(induce(E,{e for e in E if e[0]%p}))
        for h in (2,4):
            surviving=[]
            for e in E:
                x,y,d=e
                assert x%(p*p) and d%p
                if not x*y%p:continue
                ok,F,n=critical(E,p,e,h)
                if ok:surviving.append((e,F))
            print("critical",p,"precision",h,"surviving",surviving)
            assert surviving==([(expected,set())] if h==2 else [])
    elif S==remain[3]:
        mods=[(67,67),(241,241)]
        assert not liftall(E,mods,N,S,True)
        print("empty product",mods)
    else:
        assert S==remain[4]
        mods=[(193,193),(229,229),(181,181),(2,128)]
        Q=liftall(E,mods,N,S,True)
        assert len(Q)==1
        G=Q[0]
        v,a=len(G),sum(map(len,G.values()))
        assert (v,a)==(9529,51192)
        z=follow(G,1,229)
        print("product",mods,"vertices",v,"arcs",a,"reach",z)
        assert z==(False,6,86)

def main():
    if not __debug__:raise SystemExit("assertions required")
    N=400
    L=[tuple(map(int,line.split())) for line in sys.stdin if line.strip()]
    counts=lambda seq:tuple(sum(len(S)==j for S in seq) for j in (1,2,3))
    assert len(set(L))==len(L) and counts(L)==(0,216,10269)
    print("mask",counts(L),flush=True)
    live=[];left={}
    for S in L:
        C=run(N,S)
        if not C:continue
        live.append(S)
        H=[F for E in C for F in refine_more(E,S,N)]
        if H:left[S]=H
    print("scalar",counts(live),"adaptive",counts(left),flush=True)
    assert len(live)==58 and set(left)==set(remain)
    for S in remain:
        H=left[S]
        print("adaptive",S,[(len(E),sum(map(len,E.values()))) for E in H])
        last(S,H,N)
    print("R81-O PASS")

if __name__=='__main__':main()
