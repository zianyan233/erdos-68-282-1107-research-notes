# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


from eliminate import Poly


class Ext:
    """Basis 1,A,B,AB; A*A=D1, B*B=D2."""
    def __init__(self,x):
        if isinstance(x,Ext):
            self.v=x.v[:]
        elif isinstance(x,list):
            self.v=[Poly(a) for a in x]
        else:
            self.v=[Poly(x),Poly(),Poly(),Poly()]
    def __add__(self,x):
        return Ext([a+b for a,b in zip(self.v,Ext(x).v)])
    __radd__=__add__
    def __neg__(self):return Ext([-x for x in self.v])
    def __sub__(self,x):return self+(-Ext(x))
    def __rsub__(self,x):return Ext(x)+(-self)
    def __mul__(self,x):
        o=Ext(x)
        r=[Poly() for _ in range(4)]
        for i,a in enumerate(self.v):
            for j,b in enumerate(o.v):
                w=a*b
                if i&j&1:w=w*D1
                if i&j&2:w=w*D2
                r[i^j]=r[i^j]+w
        return Ext(r)
    __rmul__=__mul__
    def __pow__(self,k):
        if k==0:return Ext(1)
        if k==1:return self
        a=self**(k//2)
        return a*a*self if k%2 else a*a
    def norm(self):
        a,b,c,d=self.v
        # First eliminate B with A retained, then A.
        u=a*a+b*b*D1-D2*(c*c+d*d*D1)
        v=2*a*b-2*D2*c*d
        return u*u-D1*v*v


v=Poly([0,1])
L1=v*(v-1)
L2=4-v
D1=L1*(4*v-3*L1)
D2=L2*(4*v-3*L2)
A=Ext([0,1,0,0])
B=Ext([0,0,1,0])


def invseries(roots,N):
    # Coefficients of product (1-z*x_j)^(-2).
    values=[Ext(1)]+[Ext(0) for _ in range(N)]
    for x in roots:
        for _ in range(2):
            for i in range(1,N+1):
                values[i]=values[i]+x*values[i-1]
    return values


def generic():
    m1=A+2*v-L1
    m2=B+2*v-L2
    c1=-A+2*v-L1
    c2=-B+2*v-L2
    f=invseries([c1,c2],3)
    m=invseries([m1,m2],3)
    l=invseries([Ext(2*v),Ext(2*L1),Ext(2*L2)],3)
    a=f[1]-m[1]
    z=f[2]-a*f[1]-m[2]
    tests=[z*c1*c2-a*m1*m2*(2*v)]
    tests+=[f[j]-a*f[j-1]-m[j]-z*l[j-2] for j in range(3,4)]
    G=tests[0].norm().gcd(tests[1].norm()).pp()
    print("norm degrees",*(p.norm().d for p in tests))
    print("gcd ascending",G.c)
    print("removing degeneracies",G.strip(v*(L1-L2)*D1*D2*(L1-v)*(L2-v)))
    assert G.strip(v*(L1-L2)*D1*D2*(L1-v)*(L2-v)).c == [1]


if __name__ == '__main__':
    generic()
