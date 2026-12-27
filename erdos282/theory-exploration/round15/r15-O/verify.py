# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
if not __debug__:raise RuntimeError("assertions required")
A=(8,11,16,13,16,11,8,13)
def words(L,offset=4):
    d={():0}
    for l in range(1,L+1):
        out={}
        for w,b in d.items():
            for z in range(13):
                x=y=b+13**(l-1)*z
                m=13**l
                for j in range(4*(l-1)):
                    i=(offset+j)%8
                    y=y*(y+A[(i+1)%8])%m
                    if A[i]==13:
                        assert y%13==0
                        y//=13
                        m//=13
                    else:y=y*pow(A[i],-1,m)%m
                if y%13 in ((6,9) if (offset+4*(l-1))%8 else (4,11)):
                    assert w+(y%13,) not in out
                    out[w+(y%13,)]=x
        d=out
        assert len(d)==2**l
    return d
from itertools import product
def make(l,S):
    w=words(l)
    def tag(x,y):
        a=11*(x+y+11);h=0
        while a%13==0:a//=13;h+=1
        return None if h>=l-1 else (pow(a*pow(x+11,-2,169),12,169)-1)//13
    g={}
    for v in product((0,1),repeat=l+2*max(S)):
        u=tuple(((6,9) if not i%2 else (4,11))[z] for i,z in enumerate(v))
        g[v[:-2],v[2:]]=tuple(tag(w[u[:l]],w[u[2*j:2*j+l]]) for j in S)
    return g
def pairs(g):
    d={}
    for (s,t),v in g.items():d.setdefault(v,[]).append((s,t))
    return {((x,a),(y,b)) for u in d for v in d if all(i==j or i==None or j==None for i,j in zip(u,v)) for x,y in d[u] for a,b in d[v]}
def main():
    g=make(7,(1,2,3))
    assert len(g)==8192 and len(set(g.values()))==518
    h=pairs(g)
    ns=[]
    while True:
        ns.append(len(h))
        u={s for s,t in h};v={t for s,t in h}
        n={(s,t) for s,t in h if s in v and t in u}
        if len(n)==len(h):break
        h=n
    assert ns==[670956,61120,20636,12396,9416,8496,8226]
    assert {((x,x),(y,y)) for x,y in g}<=h
    assert all((x==a)==(y==b) for (x,a),(y,b) in h)
    off={x for x in u if x[0]!=x[1]}
    assert len(off)==26 and {(y,x) for x,y in off}==off
    assert not any((y,z) in off for x,y in off for s,z in off if s==x)
    print("7 digits, shifts 1,2,3; pair counts:", ns)
    print("PASS: off-diagonal states",len(off),"edges",len(h)-len(g),"; no crossing or triangle")
if __name__=='__main__':main()
