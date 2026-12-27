# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


"""Search for R102-X certificates. The integer-only checker is verify.py."""
from pathlib import Path
from fractions import Fraction
from functools import lru_cache
from math import gcd,lcm
import json
from itertools import permutations

class V(tuple):
    def __add__(self,o):
        if isinstance(o,int) and o==0:return self
        return V(x+y for x,y in zip(self,o))
    __radd__=__add__
    def __mul__(self,k):return V(k*x for x in self)
    __rmul__=__mul__
    def __sub__(self,o):return self+o*(-1)


def simp(eq,obj):
    n=len(obj);m=len(eq)
    tab=[list(map(float,row))+[int(i==j) for i in range(m)]+[float(rhs)] for j,(row,rhs) in enumerate(eq)]
    tab.append([-float(x) for x in obj]+[0.]*(m+1))
    basis=list(range(n,n+m))
    eps=1e-8
    for _ in range(5000):
        l=min(range(n+m),key=lambda i:tab[-1][i])
        if tab[-1][l]>=-eps:
            opt=[0]*n
            for i,j in enumerate(basis):
                if j<n:opt[j]=tab[i][-1]
            return tab[-1][-1],opt,tab[-1][n:n+m]
        r=min((j for j in range(m) if tab[j][l]>eps),key=lambda j:(tab[j][-1]/tab[j][l],basis[j]))
        basis[r]=l
        fac=tab[r][l]
        pivot=tab[r]=[q/fac for q in tab[r]]
        for j in range(m+1):
            if j==r:continue
            f=tab[j][l]
            if abs(f)>eps:
                tab[j]=[q-f*p for q,p in zip(tab[j],pivot)]
    raise RuntimeError


class Hub:
    def __init__(self,r,s=1,d=1e-4,R=1.0):
        self.r,self.s=r,s
        N=r+s;late=(1<<r)-1
        H=[h for h in range(1,1<<N) if h.bit_count()>=2 and (h>>r).bit_count()<=1]
        types=[(h,False) for h in H]+[(h,True) for h in range(1,late+1)]
        self.names=['n','m','k']+[('q' if b else '')+''.join(str(i) for i in range(N) if h>>i&1) for h,b in types]
        q=len(types)+3
        var=self.var=[V(int(i==j) for i in range(q)) for j in range(q)]
        n,m,k=var[:3];z=0*n;L=sum(var[3:])
        self.obj=n
        self.L=L
        B=sum(v for (h,b),v in zip(types,var[3:]) if b)
        small=k if r==3 else m
        scales=[R*n,m,k][:r]+[(2/3)**(i+1)*small for i in range(s-1)]+[2*(2/3)**(s-1)*small]
        self.eps=d
        self.target=n*(1-2*d)
        raw=[4*B-n,3*m-2*R*n,((1-1.1*d)*n-2*m if r==3 else 2*m-(1-1.1*d)*n),3*k-2*m,self.target-L]
        raw.append(2*small-2*d*n-sum(v for (h,b),v in zip(types,var[3:]) if h>>r))
        for i in range(N):
            d=sum(v for (h,b),v in zip(types,var[3:]) if h>>i&1)
            raw.append(d-scales[i])

        if r==3:
            new=sum((v for (h,b),v in zip(types,var[3:]) if h&4 and not h>>3),z)
            cpair=sum((v for (h,b),v in zip(types,var[3:]) if h&7==4 and h>>3),z)
            raw.extend([n*(1-2.1*self.eps)-2*k-new+2*cpair])
        self.initial=[(n,1)]+[(row,0) for row in raw]
        self.steps=[]
        for C in range(1<<N):
            seq=[]
            for j in range(N):
                bit=1<<j
                if C&bit or j==N-1:seq.append(None);continue
                I=2*sum((v for (h,b),v in zip(types,var[3:]) if not b and h&bit and not h&~(C|bit)),z)
                O=sum((v for (h,b),v in zip(types,var[3:]) if h&bit and not h&C),z)
                seq.append((I,O))
            self.steps.append(seq)
        self.plans=[]
        for seq in permutations(range(N)):
            C=0;plan=[]
            for j in seq:
                if self.steps[C][j]:plan.append((C,j))
                C|=1<<j
            self.plans.append((seq,plan))
        self.count=0



@lru_cache(None)
def integer_row(v):
    a=[round(9000*x) for x in v]
    assert all(abs(9000*x-y)<1e-6 for x,y in zip(v,a))
    return a


def leaf(eq,dual):
    assert abs(dual[0])<1e-7
    m=min(x for x in dual[1:] if x>1e-8)
    for limit in (100,1000,10000,100000,1000000):
        pair=[(i,Fraction(x/m).limit_denominator(limit)) for i,x in enumerate(dual[1:]) if x>1e-8]
        den=lcm(*(x.denominator for i,x in pair))
        ints=[(i,int(x*den)) for i,x in pair]
        g=gcd(*(x for i,x in ints))
        if not g:continue
        ints=[(i,x//g) for i,x in ints if x]
        total=[0]*len(eq[0][0])
        for i,x in ints:
            total=[y+x*z for y,z in zip(total,integer_row(eq[i+1][0]))]
        if min(total)>=0 and total[0]>0:return [value for pair in ints for value in pair]
    raise ValueError(("inexact leaf",dual,min(total)))


def branch(g,eq):
    g.count+=1
    sc,pt,du=simp(eq,g.obj)
    if sc<1e-7:return leaf(eq,du)
    step={}
    for C,row in enumerate(g.steps):
        for j,io in enumerate(row):
            if io:step[C,j]=min(sum(x*y for x,y in zip(v,pt)) for v in io)
    best,seq,pl=max((sum(step[x] for x in plan),seq,plan) for seq,plan in g.plans)
    cost=sum(pt[3:])-best+2*g.eps
    if cost>=.999999:raise ValueError(("unsupported",cost,seq,pt))
    active=[g.target-g.L]
    selected=0
    for C,j in pl:
        if step[C,j]>1e-8:
            active=[p+a for p in active for a in g.steps[C][j]]
            selected |= 1<<j
    return [''.join(map(str,seq)),selected]+[branch(g,eq+[(row,0)]) for row in active]


if __name__=='__main__':
    for r in (2,3):
        g=Hub(r,3,.03,1.02)
        data=branch(g,g.initial)
        out=Path(__file__).parent/('cert%d.json'%r)
        obj={"license":"LicenseRef-AllRightsReserved-NoClaude",
             "copyright":"Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.",
             "tree":data}
        out.write_text(json.dumps(obj,separators=(',',':'))+'\n')
        print(out.name,g.count,'nodes',out.stat().st_size,'bytes',flush=True)
