# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exact small four-head turns; plus cycle detection on the equality-only graph."""
from math import gcd
from triples import scan
if not __debug__:raise RuntimeError()
def acyclic_off_diag(G):
    # A path returning to its off-diagonal start would survive trimming.
    cyc=[]
    for v in sorted(G):
        if v[0]==v[1]:continue
        todo=list(G[v]);seen=set()
        while todo:
            a=todo.pop()
            if a==v:cyc.append(a);break
            if a not in seen:seen.add(a);todo.extend(G[a])
    return cyc
def walk(a,b):
    heads=[a];ds=[]
    for _ in range(3):
        d=(b//a+1)|1
        c=a*d-b
        if c<=1 or gcd(c,b*d)!=1:return None
        a,b=c,b*d
        heads.append(c);ds.append(d)
    return heads,ds
if __name__=='__main__':
    graph=scan(159)
    assert not acyclic_off_diag(graph)
    print('off-diagonal recurrent vertices 0')
    n=m=z=0
    for A in range(4,95):
        for b in range(8*A+1,40*A,2):
            if gcd(A,b)>1:continue
            row=walk(A,b)
            if not row:continue
            (_,B,C,D),(p,q,_)=row
            if gcd(p,q*C)>1:continue
            a=A-B;beta=B-C;gamma=C-D
            j=(-pow(q,-1,p))%p
            for t in (1,2,3,11):
                e=(j*t+p//2)%p-p//2
                f,rem=divmod(e*C+t*B,p)
                assert rem==0
                E=t*t*beta**3*(t*(a+beta)-f)**2-gamma*f**4
                assert E%C==0
                n+=1;z+=int(E==0)
                if beta*gamma<0:
                    m+=1;assert E and abs(E)>=C
    print('identities',n,'equalities',z,'signed turns',m)
