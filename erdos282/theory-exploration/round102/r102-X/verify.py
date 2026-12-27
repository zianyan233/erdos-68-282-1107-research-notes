# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


"""R102-X certificate checker. Pure integer arithmetic. No imports of search tools."""
import json
from collections import Counter
from itertools import product
from pathlib import Path


def check(r):
    vcount=r+3
    shadow=(1<<r)-1
    gamma=[h for h in range(1,1<<vcount)
           if h.bit_count()>1 and (h&~shadow).bit_count()<=1]
    paid=list(range(1,shadow+1))
    # Coordinates (one,m,k), canceled layers by increasing mask, paid layers likewise.
    col=[(0,None),(0,None),(0,None)]+[(h,True) for h in gamma]+[(h,False) for h in paid]
    size=len(col)
    def vec(c=0,m=0,k=0,test=lambda h,g:0):
        return [c,m,k]+[test(h,g) for h,g in col[3:]]
    def combine(*rows):
        return [sum(x) for x in zip(*rows)]
    def times(c,row):
        return [c*x for x in row]
    H=vec(0,9000,0) if r==2 else vec(0,0,9000)
    budget=vec(8460,test=lambda h,g:-9000)
    # All row entries are 9000 times the corresponding real coefficients.
    initial=[
        vec(-9000,test=lambda h,g:0 if g else 36000),
        vec(-18360,27000),
        vec(-8703,18000) if r==2 else vec(8703,-18000),
        vec(0,-18000,27000),
        budget,
        combine(times(2,H),vec(-540,test=lambda h,g:-9000 if h&~shadow else 0))
    ]
    heights=[vec(9180),vec(0,9000),vec(0,0,9000)][:r]
    heights += [[x*c//9 for x in H] for c in (6,4,8)]
    for i,cap in enumerate(heights):
        initial.append(combine(times(-1,cap),vec(test=lambda h,g:9000 if h&(1<<i) else 0)))
    if r==3:
        def cross(h,g):
            if not h&4:return 0
            if not h&~shadow:return -9000
            if h&shadow==4:return 18000
            return 0
        initial.append(vec(8433,0,-18000,cross))
    data=json.loads((Path(__file__).parent/('cert%d.json'%r)).read_text())['tree']
    stats=Counter()
    def certify(node,rows,depth):
        stats["nodes"]+=1
        stats["maxdepth"]=max(depth,stats["maxdepth"])
        if type(node[0])==int:
            assert len(node)%2==0
            rhs=[0]*size
            for p in range(0,len(node),2):
                i,coef=node[p:p+2]
                assert type(i)==type(coef)==int and 0<=i<len(rows) and coef>0
                rhs=[x+coef*y for x,y in zip(rhs,rows[i])]
            assert min(rhs)>=0 and rhs[0]>0
            stats["integer contradictions"]+=1
            return
        perm=list(map(int,node[0]))
        mark=node[1]
        assert sorted(perm)==list(range(vcount))
        assert type(mark)==int and 0<mark<1<<(vcount-1)
        selected=[j for j in perm if mark>>j&1]
        assert len(node)==2+(1<<len(selected))
        ranks={v:i for i,v in enumerate(perm)}
        first=[];last=[]
        for h,_ in col[3:]:
            enclosed=[v for v in perm if h>>v&1]
            first.append(enclosed[0]);last.append(enclosed[-1])
        for child,bits in zip(node[2:],product((0,1),repeat=len(selected))):
            extra=budget[:]
            for i,choose in zip(selected,bits):
                for j,(_,is_cancel) in enumerate(col[3:]):
                    if choose and first[j]==i:extra[j+3]+=9000
                    if not choose and last[j]==i and is_cancel:extra[j+3]+=18000
            certify(child,rows+[extra],depth+1)
    certify(data,initial,0)
    print('r =',r,'coordinates',size,dict(stats))


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    check(2)
    check(3)
