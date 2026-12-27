# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


from graph import *


def advance(b,A,q,d,e):
    c=pulls(e,d)
    L=maxunion(b,c)
    D=P(complement(L,b))
    E=P(complement(L,c))
    R=P(complement(L,q))
    H,r=weight(e),weight(q)
    rhs=sub(mul(A,D),R)
    if not rhs or rhs[0]<=0:return None
    f,w=qr(rhs,E)
    if w or (len(f)-1)%d:return None
    u=H-(len(f)-1)//d
    if 2*u<H or 2*d*u<3*r:return None
    for n,_ in e:
        if not qr(f,comp(psi(n),T(d)))[1]:return None
    if d==1:G=f
    else:
        gs=[]
        for p in range(H-u,-1,-1):
            x=coeff(f,p*d)
            gs.append(x)
            if x:f=sub(f,scale(monom(d,p),x))
            if len(f)>p*d:return None
        if f:return None
        G=tuple(gs)
    return (e,tuple(F(x,G[0]) for x in G)),G[0]


@lru_cache(None)
def monom(d,p):
    if not p:return one
    return mul(monom(d,p-1),T(d))


def prune(arcs):
    while True:
        new=defaultdict(list)
        tos={dst for v in arcs.values() for dst,*_ in v}
        for s,v in arcs.items():
            if s not in tos:continue
            for item in v:
                if item[0] in arcs:new[s].append(item)
        if len(new)==len(arcs):return new
        arcs=new


def searchgraph(H,N,Dmax):
    opts=sorted(bases(H,N),key=lambda p:p[1])
    arcs=defaultdict(list)
    flex=defaultdict(list)
    fraw=defaultdict(list)
    count=Counter()
    for d in range(1,Dmax+1):
        candidates=[(e,g,pulls(e,d)) for e,g in opts if d*g<=2*H]
        for b,h in opts:
            for e,g,c in candidates:
                if d*g>2*h:break
                if 4*d*g<3*h:continue
                for q,r in rchoices(b,c,h):
                    if 2*d*g<3*r:continue
                    count['test']+=1
                    for item in edge(b,q,d,e):
                        if item=="flex":
                            count["flex"]+=1
                            fraw[b,r].append((q,d,e))
                            for u in range(max((3*r+2*d-1)//(2*d),(g+1)//2),g+1):
                                flex[b,r].append(((e,u),q,d))
                            continue
                        src,dst,lam=item
                        assert advance(*src,q,d,e)==(dst,lam)
                        arcs[src].append((dst,q,d,lam))
                        count["arcs"]+=1
    print("graph",H,N,Dmax,len(opts),dict(count),flush=True)
    small=prune(flex)
    print("possibly all-flex",len(small),flush=True)
    todo=list({dst for v in arcs.values() for dst,*_ in v})
    seen=set()
    depth=0
    while todo:
        following=[]
        for src in todo:
            if src in seen:continue
            seen.add(src)
            b,A=src
            r=weight(b)+1-len(A)
            for q,d,e in fraw[b,r]:
                z=advance(b,A,q,d,e)
                if z is None:continue
                dst,l=z
                arcs[src].append((dst,q,d,l))
                if dst not in seen:following.append(dst)
        todo=following
        depth+=1
        if depth>20:
            print("deep",len(todo))
            break
    print("flex paths",depth,len(seen),flush=True)
    a=prune(arcs)
    print("cycle core",len(a),sum(map(len,a.values())),flush=True)
    return a,small

if __name__=="__main__":
    a,s=searchgraph(*map(int,sys.argv[1:]))
    for src,v in a.items():
        for dst,q,d,l in v:
            if l!=4:
                print(src,'->',dst,q,d,l)
    for x,y in list(s.items())[:8]:print("all-flex?",x,y[:3])

