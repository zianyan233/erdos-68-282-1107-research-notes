# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Independent check using choice residues rather than lifting denominators."""
from math import gcd,isqrt
from functools import lru_cache
if not __debug__:raise RuntimeError
primes=[p for p in range(2,100) if all(p%i for i in range(2,isqrt(p)+1))]
M={p:p for p in primes};M.update({2:128,3:243,5:125,7:49})
@lru_cache(None)
def transfer(p,a,y,g,old):
    m=M[p];s=1
    while g%(s*p)==0:s*=p
    ans=set()
    inv=pow(g//s,-1,m)
    for d in range(m*s):
        if p==2 and d%2==0:continue
        b=a*d-g*y
        if b%m not in old or a%p==b%p==0:continue
        if d*d%s or (y%p==0 and d*d%(s*p)==0):continue
        z=b*d//s*inv%m
        if y%p==z%p==0:continue
        ans.add(z)
    return frozenset(ans)
@lru_cache(None)
def perms(prev,a,g0):
    residues={(g0*a-prev)*i*i%(2*a) for i in range(1,2*a,2)}
    forw=[]
    for y in range(2,a+4):
        if (y+a)%2==0 or gcd(y,a)>1:continue
        for g in range(1,(2*a-1)//y+1,2):
            if gcd(g,a)>1 or (prev and g0*(g*y-a)%(2*a) not in residues):continue
            forw.append((y,g))
    return forw
def options(state):
    prev,a,g0,history=state
    for y,g in perms(prev,a,g0):
        T=[]
        for p,old in zip(primes,history):
            A=transfer(p,a,y,g,old)
            if not A:break
            T.append(A)
        else:yield (a,y,g,tuple(T))
if __name__=='__main__':
    main=(0,4,1,tuple(frozenset(range(3%p,M[p],p)) if p<5 else frozenset(range(M[p])) for p in primes))
    for a in range(4,104,3):
        nxt=list(options(main))
        main,=[t for t in nxt if t[1]==a+3]
        paths={t:((t[1],t[2]),) for t in nxt if t!=main}
        depth=0
        while paths and depth<40 and len(paths)<2000:
            paths={v:h+((v[1],v[2]),) for u,h in paths.items() for v in options(u)}
            depth+=1
        print(a,depth,len(paths),next(iter(paths.values()),())[:10])
        if a<67:assert not paths
        if paths:break
