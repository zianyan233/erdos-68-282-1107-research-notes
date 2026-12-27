# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


"""Exact coefficient test for B,D,H,B (map degree 5)."""
from fractions import Fraction as Rat
from math import gcd, lcm, factorial
from functools import reduce
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"round86"/"r86-X"))
from eliminate import Poly


class Laurent:
    def __init__(self,data=0):
        if isinstance(data,Laurent): data=data.c
        if not isinstance(data,dict): data={(0,0):data}
        self.c={k:Rat(x) for k,x in data.items() if x}

    def __neg__(self): return Laurent({k:-v for k,v in self.c.items()})
    def __add__(self,o):
        c=self.c.copy()
        for k,v in Laurent(o).c.items(): c[k]=c.get(k,0)+v
        return Laurent(c)
    __radd__=__add__
    def __sub__(self,o): return self+(-o)
    def __rsub__(self,o): return (-self)+o
    def __mul__(self,o):
        c={}
        for (i,j),v in self.c.items():
            for (x,y),w in Laurent(o).c.items():
                k=i+x,j+y
                c[k]=c.get(k,0)+v*w
        return Laurent(c)
    __rmul__=__mul__
    def __truediv__(self,o):
        ((i,j),v),=Laurent(o).c.items()
        return Laurent({(x-i,y-j):w/v for (x,y),w in self.c.items()})
    def __rtruediv__(self,o): return Laurent(o)/self
    def __pow__(self,n):
        assert n>=0
        if n==0: return Laurent(1)
        if n==1: return self
        a=self**(n//2)
        return a*a if n%2==0 else a*a*self

    def integral(self):
        """Remove monomial and rational units. Return list, indexed by s-degree, of Poly in y."""
        den=reduce(lcm,(v.denominator for v in self.c.values()))
        a=min(i for i,j in self.c); b=min(j for i,j in self.c)
        h=max(i for i,j in self.c); k=max(j for i,j in self.c)
        z=[[0]*(1+h-a) for j in range(1+k-b)]
        for (i,j),v in self.c.items(): z[j-b][i-a]=int(v*den)
        g=reduce(gcd,(v for row in z for v in row))
        return [Poly(row)//g for row in z]


def mul(*ps):
    z=[Laurent(1)]
    for p in ps:
        a=[Laurent()]*(len(z)+len(p)-1)
        for i,v in enumerate(z):
            for j,w in enumerate(p): a[i+j]=a[i+j]+v*w
        z=a
    return z


def equations():
    y=Laurent({(1,0):1}); s=Laurent({(0,1):1})
    b=3-1/y
    a=2*y
    f=mul([1,-a],[(i+1)*b**i for i in range(6)],range(1,7))
    u=-f[1]/2
    v=(s-f[2]+3*u*u)/2
    M=[v,u,1]
    m=[Laurent(1)]
    msq=mul(M,M)[::-1]
    for j in range(1,6):
        m.append(-sum(msq[i]*m[j-i] for i in range(1,min(j,4)+1)))
    assert not (f[1]-m[1]).c and not (f[2]-m[2]-s).c
    p=-(f[3]-m[3])/(2*s)
    q=(3*p*p-(f[4]-m[4])/s)/2
    r=(-4*p**3+6*p*q-(f[5]-m[5])/s)/2
    L=[r,q,p,1]
    C=[b,-b-1,1]
    P=mul(C,M,L)
    A=P[6]/3
    B=P[5]/3-A*A
    d=3*A*B*B-P[2]
    W=[B,A,1]
    V=[-d]+mul(W,W)
    eq=[v-w for v,w in zip(P,mul(V,W))]
    for i in (7,6,5,2): assert not eq[i].c
    return [eq[j].integral() for j in (4,3,1,0)]


def det(A):
    """Bareiss with integer row swaps."""
    n=len(A)
    sign=1
    old=1
    for j in range(n-1):
        for i in range(j,n):
            if A[i][j]: break
        else: return 0
        if i!=j:
            A[i],A[j]=A[j],A[i]
            sign=-sign
        v=A[j][j]
        for i in range(j+1,n):
            a=A[i][j]
            for k in range(j+1,n):
                x=v*A[i][k]-a*A[j][k]
                assert x%old==0
                A[i][k]=x//old
        old=v
    return sign*A[-1][-1]


def value(p,t):
    x=0
    for a in p.c[::-1]: x=t*x+a
    return x


def at(f,g,t):
    M=[]
    for p,n in ((f,len(g)-1),(g,len(f)-1)):
        v=[value(x,t) for x in p]
        M.extend([[0]*i+v+[0]*(n-1-i) for i in range(n)])
    return det(M)


def deg(f):
    return max(v.d for v in f),len(f)-1


def resultant(f,g):
    a,b=deg(f); A,B=deg(g)
    n=a*B+b*A
    v=[at(f,g,t) for t in range(n+1)]
    p=Poly()
    c=Poly(1)
    for j in range(n+1):
        z=factorial(j)
        assert v[0]%z==0
        p=p+c*(v[0]//z)
        v=[b-a for a,b in zip(v,v[1:])]
        c=c*Poly([-j,1])
    assert value(p,-2)==at(f,g,-2)
    return p.pp()


def run():
    eq=equations()
    print("bidegrees",[deg(e) for e in eq])
    y=Poly([0,1])
    bad=y*(2*y-1)*(y-1)
    G=Poly()
    assert [deg(e) for e in eq]==[(12,4),(16,6),(24,9),(28,10)]
    for g in eq[1:]:
        R=resultant(eq[0],g)
        print("res degree",R.d,flush=True)
        G=G.gcd(R).strip(bad)
        print("gcd",G,flush=True)
        if G.d==0: break
    print("final",G.c)
    assert G.c==((5*y-2)**6).c


if __name__=="__main__":
    run()

