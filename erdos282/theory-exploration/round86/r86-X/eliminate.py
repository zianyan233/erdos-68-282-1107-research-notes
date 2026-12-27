# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


from functools import reduce
from math import gcd


class Poly:
    def __init__(self,v=0):
        if isinstance(v,Poly): v = v.c[:]
        elif isinstance(v,int): v = [v]
        self.c = list(v)
        while self.c and not self.c[-1]: self.c.pop()

    @property
    def d(self): return len(self.c)-1
    def __bool__(self): return bool(self.c)
    def __neg__(self): return Poly([-v for v in self.c])
    def __getitem__(self,i): return self.c[i] if i<len(self.c) else 0
    def __add__(self,other):
        o=Poly(other)
        return Poly([self[i]+o[i] for i in range(max(self.d,o.d)+1)])
    __radd__=__add__
    def __sub__(self,o): return self+(-o)
    def __rsub__(self,o): return (-self)+o
    def __mul__(self,other):
        o=Poly(other)
        if not self or not o: return Poly(0)
        out = [0]*(self.d+o.d+1)
        for i,v in enumerate(self.c):
            for j,w in enumerate(o.c): out[i+j]+=v*w
        return Poly(out)
    __rmul__=__mul__
    def __pow__(self,k):
        assert k>=0
        if k==0:return Poly(1)
        a=self**(k//2)
        b=a*a
        return b*self if k%2 else b
    def __floordiv__(self,n):
        assert isinstance(n,int) and all(v%n==0 for v in self.c)
        return Poly([v//n for v in self.c])
    def shift(self,k): return Poly([0]*k+self.c)
    def pp(self):
        if not self: return self
        g=abs(reduce(gcd,self.c))*(-1 if self.c[-1]<0 else 1)
        return self//g
    def rem(self,o):
        r=self
        while r and r.d>=o.d:
            r=(r*o[-1]-o.shift(r.d-o.d)*r[-1]).pp()
        return r
    def gcd(self,o):
        p,q=self.pp(),o.pp()
        while q: p,q=q,p.rem(q)
        return p
    def strip(self,o):
        if not self: return self
        p=self
        while True:
            g=p.gcd(o)
            if g.d<=0: return p
            q=Poly()
            while p and p.d>=g.d:
                coeff=p[-1]//g[-1]
                assert coeff*g[-1]==p[-1]
                q=q+Poly(coeff).shift(p.d-g.d)
                p=p-g.shift(p.d-g.d)*coeff
            assert not p
            p=q.pp()
    def __repr__(self):
        return repr(self.c) if self.d<=12 else ('<deg %d>'%self.d)


def mul(*polys):
    out=[Poly(1)]
    for p in polys:
        r=[Poly()]*(len(out)+len(p)-1)
        for i,x in enumerate(out):
            for j,y in enumerate(p): r[i+j] = r[i+j]+x*y
        out=r
    return out


def setup(branch):
    t=Poly([0,1])
    if branch=='sym':
        D=2*(8*t*t-8*t+3)
        R=D+2*(4-8*t)
        C=D+2*t*(4-8*t)
        E=D
        m=[C,Poly(),D]
        p=[R,Poly(),D]
        l=[Poly(),2*C-(R+D)//2,Poly(),D]
    elif branch=='asym':
        D=8*t**3
        R=8*t**4
        C=2*t*t*(3*t*t+1)
        E=3*t**4-4*t**3+1
        m=[C,E,E]
        p=[R,Poly(),E]
        l=[2*C-R,E+2*C-(R+D)//2,2*E,E]
    elif branch=='vertical':
        D=E=R=Poly(1)
        m=[Poly(),Poly(),D]
        p=[D,Poly(),D]
        l=[Poly(),-D,Poly(),D]
    else: raise ValueError
    b=mul(m,m)
    for i in range(3): b[i]=b[i]-D*p[i]
    delta=[E*x-y for x,y in zip(mul(p,l,l),mul(b,m,m))]
    assert all(not v for v in delta[3:])
    return delta[:3],mul(b,m,m,l,l),D*E


def inspect(branch):
    d,g,bad=setup(branch)
    bad=bad*d[2]
    if not bad:
        print(branch,'degree failure')
        return
    rem=g[:]
    quot=[Poly()]*13
    for i in range(12,-1,-1):
        q=rem[i+2]
        rem=[x*d[2] for x in rem]
        quot=[x*d[2] for x in quot]
        quot[i]=q
        for j in range(3):
            rem[i+j]=rem[i+j]-d[j]*q
        if i==7: top=quot[:]
        assert not rem[i+2]
    R=rem[0].gcd(rem[1]).strip(bad)
    before=R.d
    # Top six coefficients W_j of (d2^6 * G/delta) for j=7,...,12.
    # W/W12 = (z^3+a z^2+b z)^4 + c(z^3+a z^2+b z)^3 + ...
    # Set A=4 D0 a, B=32 D0^2 b, C=32 D0^3 c, D0=W12.
    D0,A=top[12],top[11]
    B=8*D0*top[10]-3*A*A
    C=32*D0*D0*top[9]-2*A**3-3*A*B
    f8=512*D0**3*top[8]-2*A**4-12*A*A*B-3*B**2-12*A*C
    R=R.gcd(f8).pp()
    print(branch,'remainder gcd degree',before,'after z^8 composition',R)
    assert R.c == ([1,-4,6,-4,1] if branch=='sym' else [1])


if __name__ == '__main__':
    for b in ('sym','asym','vertical'): inspect(b)
