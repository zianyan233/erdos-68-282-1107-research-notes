# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


"""Find a polynomial route to an infinite integer orbit, not a test on inputs."""
from sweep import *

def sq(p):return mul(p,p)
def DD(p):return len(p)-1

palette=()
@lru_cache(120000)
def prod(v):
    if not v:return one
    return mul(palette[v[0]],prod(v[1:]))

def records(m):
    def rec(start,tup,wt):
        if tup:yield tup,wt
        for i in range(start,len(palette)):
            w=DD(palette[i])
            if wt+w<=m:yield from rec(i,tup+(i,),wt+w)
    yield from rec(0,(),0)


@lru_cache(None)
def act(c,v):
    return comp(prod(v),c)

@lru_cache(None)
def factor(c,w):
    a=act(c,w)
    fits=[]
    for i,p in enumerate(palette):
        while True:
            q,r=qr(a,p)
            if r:break
            fits.append(i);a=q
    return tuple(fits),a


def tally(v):
    return {i:v.count(i) for i in set(v)}

def splits(freq):
    choices=[ [ (i,)*e for e in range(j+1)] for i,j in sorted(freq.items())]
    for raw in itertools.product(*choices):yield sum(raw,())

def arcraw(H,maps):
    states=sorted(records(H),key=lambda z:z[1])
    print('states',len(states),flush=True)
    bysub=defaultdict(list)
    for v,h in states:
        b=tally(v)
        for sub in splits(b):
            if sub:bysub[sub].append((v,h,b))
    count=Counter()
    def makemap(c):
        d=DD(c)
        cache={}
        for w,g in states:
            u=d*g
            if u>2*H:break
            f,X=factor(c,w)
            if 2*DD(prod(f))<u:continue
            choices=cache.get((f,u))
            if choices is None:
                a=tally(f)
                found=set()
                choices=[]
                for sub in splits(a):
                    if 2*DD(prod(sub))<u:continue
                    for v,h,b in bysub[sub]:
                        if v in found:continue
                        if 4*u<3*h or u>2*h:continue
                        found.add(v)
                        full={i:j for i,j in a.items() if b.get(i)==j}
                        size=DD(prod(tuple(i for i,j in a.items() for _ in range(min(j,b.get(i,0))))))
                        L0=tuple(sorted(v+tuple(i for i,j in a.items() for _ in range(j-b.get(i,0)))))
                        if size+sum(DD(palette[i])*j for i,j in full.items())<u:continue
                        # L=lcm(V,W(T)); Q=L/J for any J supported on tied factors.
                        for J in splits(full):
                            p=u+h-size-DD(prod(J))
                            if p>h or 2*p<h or 3*p>2*u:continue
                            choices.append((v,h,p,prod(J),prod(L0)))
                cache[f,u]=choices
            for v,h,p,J,L0 in choices:
                count[d]+=1
                L=mul(L0,X)
                yield v,h,p,J,L,c,w,g
        print("raw with map",c,"cumul",count[d],flush=True)
    for c in maps:yield from makemap(c)

@lru_cache(200000)
def pair(L,v,c,w):
    D=sq(quo(L,prod(v)))
    E=sq(quo(L,act(c,w)))
    return D,E

def recover(v,h,p,J,L,c,w,g):
    # A/V² - 1/Q² = A'(c)/W(c)²
    D,E=pair(L,v,c,w)
    a=2*(h-p);d=DD(c)
    rhs=sub(sq(J),D+(0,)*a)
    z=(3*p+2*d-1)//(2*d)
    if z>g:return
    X=[D+(0,)*i for i in range(a-1,-1,-1)]
    Y=[neg(mul(E,monomc(c,i))) for i in range(2*(g-z),-1,-1)]
    terms=X+Y+[neg(rhs)]
    N=max(map(len,terms))
    eq=list(zip(*( ((0,)*(N-len(t))+t) for t in terms)))
    ans=solve(eq,len(terms))
    if ans is None:return
    if ans==():
        yield 'flex'
        return
    A=one+ans[:a]
    G=strip(ans[a:])
    r=test(A,G,v,w,g)
    if r is None:return
    dst,lam=r
    yield (v,A),dst,lam


def test(A,G,v,w,g):
    if not G or G[0]<=0 or len(G)%2==0:return
    u=g-(len(G)-1)//2
    if 2*u<g:return
    for i in set(v):
        if not qr(A,palette[i])[1]:return
    for i in set(w):
        if not qr(G,palette[i])[1]:return
    return (w,tuple(F(x,G[0]) for x in G)),G[0]


@lru_cache(None)
def monomc(c,p):
    return one if not p else mul(monomc(c,p-1),c)

def advance2(A,v,h,p,J,L,c,w,g):
    D,E=pair(L,v,c,w)
    rhs=sub(mul(A,D),sq(J))
    d=DD(c)
    if not rhs or rhs[0]<=0:return
    f,rem=qr(rhs,E)
    if rem or (len(f)-1)%(2*d):return
    u=g-(len(f)-1)//(2*d)
    if 2*u<g or 2*d*u<3*p:return
    if c==var:G=f
    else:
        G=[]
        for k in range((len(f)-1)//d,-1,-1):
            b=coeff(f,k*d)
            G.append(b)
            if b:f=sub(f,scale(monomc(c,k),b))
            if len(f)>k*d:return
        if f:return
    return test(A,G,v,w,g)


def explore(H,ns,qs,mapset):
    global palette
    palette=tuple((1,i) for i in range(-ns,ns+1))+(
        (1,0,1),(1,0,2),(1,0,-2),(1,1,1),(1,-1,1),
        (1,0,3),(1,0,-3),(1,2,2),(1,-2,2),(1,1,-1),(1,-1,-1)
    )[:qs]
    maps=[var,(1,0,0),(1,0,1),(1,0,-1),(1,0,-2),(1,1,0),(1,1,1),
          (1,1,-1),(1,1,-2),(1,0,2),(1,0,1,0),(1,0,0,0),(1,0,-3,0),
          (1,0,-1,0),(1,0,0,1),
          (1,-1,0),(1,-1,1),(1,-1,-1),(1,-1,-2),(1,2,1),(1,2,0),
          (1,-2,1),(1,-2,0),(1,-1,0,1)][:mapset]
    arcs=defaultdict(list)
    flex=defaultdict(list)
    fraw=defaultdict(list)
    count=Counter()
    for a in arcraw(H,maps):
        v,h,p,J,L,c,w,g=a
        d=DD(c)
        count['test']+=1
        for item in recover(*a):
            if item=="flex":
                count["flex"]+=1
                fraw[v,p].append(a)
                for u in range(max((3*p+2*d-1)//(2*d),(g+1)//2),g+1):
                    flex[v,p].append(((w,u),c))
                continue
            src,dst,lam=item
            assert advance2(src[1],*a)==(dst,lam)
            arcs[src].append((dst,quo(L,J),c,lam))
            count["arcs"]+=1
    print("graph",H,ns,qs,mapset,dict(count),flush=True)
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
            v,A=src
            p=DD(prod(v))-(len(A)-1)//2
            for a in fraw[v,p]:
                z=advance2(A,*a)
                if z is None:continue
                dst,l=z
                _,_,_,J,L,c,w,_=a
                arcs[src].append((dst,quo(L,J),c,l))
                if dst not in seen:following.append(dst)
        todo=following
        depth+=1
        if depth>25:
            print("deep",len(todo))
            break
    print("flex paths",depth,len(seen),flush=True)
    a=prune(arcs)
    print("cycle core",len(a),sum(map(len,a.values())),flush=True)
    for src,y in a.items():
        for dst,Q,c,lam in y:
            if lam!=4:
                print(prod(src[0]),src[1],"via",Q,c,"->",prod(dst[0]),dst[1],lam)
    return a,small

if __name__=="__main__":
    explore(*map(int,sys.argv[1:]))

