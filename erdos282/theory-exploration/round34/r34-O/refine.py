# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Keep only edges on cycles before each extra right extension."""
from collections import Counter,defaultdict
from principal import cases,data
from walk import W,lap
if not __debug__:raise RuntimeError()
def recurrent(G):
    H={t:set(u) for t,u in G.items()}
    for k in G:
        for t in G:
            if k in H[t]:H[t].update(H[k])
    return {t:{u for u in G[t] if t in H.get(u,())} for t in G if t in H[t]}
def test(case,extra=0,depth=6):
    i,j,p,X,Z=case
    S,T,M,c,J=data(*case)
    A=(W[i]*3)[j:]
    R=J*p**(1+extra)
    def lift(t,Y,m):
        x=Y[t[:-1]];z=Y[t[1:]]
        a=m
        while a<m*J:
            y=lap(A,p,x,a*p)[0]
            d=lap(A,p,x+a,a*p)[0]-y
            step=a//J
            assert (z-y)%step==d%step==0
            x+=a*((z-y)//step*pow(d//step,-1,p)%p)
            a*=p
        assert lap(A,p,x,a)[0]==z
        return x
    m=M*J
    V={1:{t:{(t[1],s) for s in S if (t[1],s) in T} for t in T}}
    mod=p
    for l in range(2,depth+1):
        H=defaultdict(dict)
        # Refine from a common known precision to min(R,m).
        new=min(J*p if l==2 else mod*p,R,m)
        for old,G in V.items():
            for t,outs in G.items():
                for u in outs:
                    s=(T[t]+T[u]+c)%m;b=m
                    if not s:r=p;val=1
                    else:
                        while s%p==0:s//=p;b//=p
                        r=min(new,b);val=pow(s,p-1,r)
                    if (old-val)%min(mod,r):continue
                    for h in range(old if mod>=r else val,new,max(mod,r)):
                        H[h].setdefault(t,set()).add(u)
        mod=new
        V={k:F for k,G in H.items() if (F:=recurrent(G))}
        total=sum(len(G) for G in V.values())
        long=sum(u!=t[:2][::-1] for G in V.values() for t in G for u in (v[:2] for v in G[t]))
        print('window',i,l,'mod',mod,'nodes',total,'branch',sum(len(s)>1 for G in V.values() for s in G.values()),'nonrev',long)
        if not long and mod==R:break
        if l==depth:break
        E={t+u[-1:] for G in V.values() for t in G for u in G[t]}
        T={t:lift(t,T,m) for t in E};m*=J
        V={k:{t+u[-1:]:{u+w[-1:] for w in G[u]} for t in G for u in G[t]} for k,G in V.items()}
    return V
if __name__=='__main__':
    for k,num in [(0,64),(1,576),(2,64),(4,100),(5,64)]:
        V=test(cases[k])
        assert sum(len(G) for G in V.values())==num
        assert all(t[0]==t[2] for G in V.values() for t in G)
