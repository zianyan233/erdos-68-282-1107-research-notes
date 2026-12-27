# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
from math import gcd
from itertools import product
from functools import lru_cache
from collections import Counter
from sys import argv
from time import perf_counter
@lru_cache(None)
def fac(n):
    L=[];p=2
    while p*p<=n:
        if n%p==0:
            w=1
            while n%p==0:n//=p;w*=p
            L.append((p,w))
        p+=1
    if n>1:L.append((n,n))
    return tuple(L)
def sf(n):
    p=2
    while p*p<=n:
        while n%(p*p)==0:n//=p*p
        p+=1
    return n
@lru_cache(None)
def pp(n,p):
    x=1
    while n%p==0:n//=p;x*=p
    return x
@lru_cache(None)
def square(x,k):
    if (k-1)%gcd(2*x,8) and x%2==0:return False
    return all(p==2 or pow(k,p//2,p)==1 for p,_ in fac(x))
@lru_cache(None)
def cap(p):
    if p==2:return 512
    if p==3:return 243
    if p==5:return 125
    if p==7:return 343
    return p*p
def full(p,allow):
    h=cap(p)
    return frozenset((h,a) for a in range(1,h) if p in allow or a%p)
def trans(L,p,x,r,g,allow):
    out=set(); q=pp(x,p); f=pp(g,p); b=pp(r,p); M=cap(p)
    D=x//q*(g//f); c=pow(D,-1,M)
    for h,a in L:
        if h<=q or (a+r)%q or min(b,gcd(h,a)**2)!=f:continue
        w=gcd(2*a+r,h)
        if p==2 and (2*a+r)%(2*h)==h:w*=2
        m=min(M,h*w//(q*f))
        if m<=1:continue
        z=(a*(a+r)//(q*f))*c%m
        if z and (z%p or p in allow):out.add((m,z))
    return frozenset(out)
@lru_cache(None)
def possible(x,r,allow):
    y=[];P=[]
    for p,w in fac(r):
        if p==2:C=(w,)
        elif p in allow:
            C=[1];u=w
            while u>1:C.append(u);u//=p*p
        else:C=(1,w)
        P.append((p,w));y.append(C)
    for d in product(*y):
        a=1;act=[];out=[]
        for (p,w),v in zip(P,d):
            a*=v
            if p in allow or p==2:continue
            (act if v>1 else out).append(p)
        if 1<a<=MAX and all(w<cap(p) for p,w in fac(a)):
            yield a,r//a,tuple(act),tuple(out)
def newly(p,path):
    m=set(range(1,p))
    for x,r,g in path:
        if x%p==0:raise ValueError
        c=pow(x*g,-1,p)
        m={z*(z+r)*c%p for z in m if (z+r)%p}
        if not m:break
    return m
def close(path,allow):
    for p in {p for x,_,_ in path for p,_ in fac(x)}:
        L=full(p,allow); seen=set()
        while L not in seen:
            seen.add(L)
            for x,r,g in path:
                L=trans(L,p,x,r,g,allow)
                if not L:return p
    return 0
def solve(N,T,A=2,allow=(3,),limit=1000000):
    global MAX,possible
    MAX=N
    if not hasattr(possible,'wrapped'):
        fn=possible.__wrapped__
        @lru_cache(None)
        def wrap(x,r,allow):return tuple(fn(x,r,allow))
        possible=wrap;possible.wrapped=True
    possible.cache_clear()
    ct=Counter();fails=Counter();best=[];start=perf_counter()
    def dfs(path,x,d,bad,neg):
        nonlocal best
        h=len(path);ct[h]+=1
        if h>len(best):best=path
        if h>=T or sum(ct.values())>=limit:return
        for r in range(1+x%2,2*x,2):
            if gcd(r,x)>1:continue
            if path and not square(x,-path[-1][0]*sf(path[-1][2])*r):continue
            for y,g,act,ext in possible(x,r,allow):
                if y<A or any(p in bad for p in act) or any(p in d for p in ext):continue
                if y==A and (not path or not square(y,-x*sf(g)*path[0][1])):continue
                nxt={}
                for p,L in d.items():
                    if type(L)==set:
                        if x%p==0:
                            if -r%p not in L:break
                            m=cap(p)//pp(x,p);B=frozenset((m,z) for z in range(1,m) if z%p)
                        else:
                            C=pow(x*g,-1,p);B={z*(z+r)*C%p for z in L if (z+r)%p}
                    else:B=trans(L,p,x,r,g,allow)
                    if not B:break
                    nxt[p]=B
                else:
                    w=path+[(x,r,g)]
                    for p in act:
                        if p not in nxt:nxt[p]=newly(p,w)
                    if any(not s for s in nxt.values()):continue
                    if y==A:
                        p=close(w,allow)
                        if not p:
                            print('CANDIDATE',w,flush=True);raise SystemExit
                        fails[p]+=1
                    else:dfs(w,y,nxt,bad|set(ext),neg or r<x)
    D={p:full(p,allow) for p in (2,*allow,*(p for p,_ in fac(A)))}
    dfs([],A,D,set(),False)
    print(A,N,len(best),sum(ct.values()),fails,round(perf_counter()-start,3), [x for x,_,_ in best],flush=True)
if __name__=='__main__':
    solve(*(int(k) for k in argv[1:]))
