# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Five-head arithmetic, return concatenation and a real repeated block."""
from fractions import Fraction as Q
from functools import lru_cache
from random import Random


@lru_cache(None)
def factors(n):
    assert n>0 and n%2
    u=[]
    p=3
    while p*p<=n:
        while n%p==0:
            u.append(p)
            n//=p
        p+=2
    if n>1:u.append(n)
    return u


def jac(x,n):
    y=1
    for p in factors(n):
        z=pow(x,(p-1)//2,p)
        y*=z if z<2 else -1
    return y


def unit_square(x,n):
    return all(pow(x,(p-1)//2,p)==1 for p in factors(n))


def history(A,W):
    L=len(W)
    x={0:Q(A)}
    y={}
    E=max(max(v,2*d+v) for d,v in W)
    for m in range(1,L+1):
        d,v=W[-m]
        y[m]=(x[m-1]+v)/2
        x[m]=y[m]+d
        assert x[m]>0
    H=int(x[L]*(1<<L))
    r=(H&-H).bit_length()-1
    if r>L-5:return 0
    a,b,c,d,e=[D[r+q]*(1<<q) for D,q in ((x,4),(y,4),(x,3),(y,3),(x,2))]
    assert all(z.denominator==1 and z%2==1 and 0<z<=16*E+(A>>r) for z in (a,b,c,d,e))
    a,b,c,d,e=map(int,(a,b,c,d,e))
    s=W[-r-5][1];u,v=W[-r-4];w,t=W[-r-3]
    assert a-b==16*u and b-c==8*v and c-d==8*w and d-e==4*t
    for z,k,l in ((a,s,2*u),(b,2*u,2*v),(c,2*v,w),(d,w,t)):
        if not unit_square(k*l,z):return 1
    assert jac(s,a)==jac(t,e)!=0
    if (s-t)%4:return 2
    i=int(x[r+4].numerator*pow(x[r+4].denominator,-1,s)%s)
    j=int(x[r+2].numerator*pow(x[r+2].denominator,-1,t)%t)
    for residue in (1,3):
        X=residue+4*((i-residue)*pow(4,-1,s)%s)
        Z=residue+4*((j-residue)*pow(4,-1,t)%t)
        assert jac(s,X)==jac(t,Z)!=0
    return 3


def tests():
    rnd=Random(8701)
    choices=[(d,v) for d in range(-15,16,2) for v in range(1,34,2) if 2*d+v>0]
    seen=[0]*4
    for _ in range(12000):
        W=rnd.choices(choices,k=rnd.randrange(5,13))
        seen[history(rnd.randrange(3,150,2),W)]+=1
    assert min(seen)>0
    print('inverse windows: too short, prime fail, phase fail, wheel fail',seen)


def nested():
    Q=[(-1,5),(3,7),(1,1),(3,11),(1,9)]
    W=[];N=[]
    for j in range(13):
        S=[(j*2+1,7)]
        N.append(len(W)+len(S)+len(Q))
        W=W+S+Q+W
    assert sum(N)==len(W)
    for m in (1,3,5,7,9,11,13,15):
        # Directly compose the affine updates over the finite word.
        a,b=1%m,0
        maps=[(a,b,0)]
        for n,(d,v) in enumerate(W,1):
            a=2*a%m
            b=(2*b-2*d-v)%m
            maps.append((a,b,n%4))
        def compose(g,h):
            a,b,s=g;c,d,t=h
            return (a*c%m,(a*d+b)%m,(s+t)%4)
        for i in range(len(N)):
            F=maps[0]
            for j in range(i,len(N)):
                F=compose(F,maps[N[j]])
                cut=sum(N[i:j+1])
                assert F==maps[cut]
                assert W[cut-len(Q):cut]==Q
        collision=any(maps[sum(N[i:j])]==maps[0]
                      for i in range(len(N)) for j in range(i+1,len(N)+1))
        partial=[maps[sum(N[:i])] for i in range(len(N)+1)]
        assert collision==(len(set(partial))<len(partial))
        assert collision or len(N)<4*m*m
    print('nested cuts',len(N),'pairs',len(W))


def actual():
    F=Q(51,18796450763029845571124993)
    H=[F.numerator]
    for _ in range(8):
        x,b=F.numerator,F.denominator
        assert b>3*x
        n=(b+x-1)//x
        if not n%2:n+=1
        F-=Q(1,n)
        assert F.numerator==x*n-b and F.denominator==b*n
        H.append(F.numerator)
    assert H==[51,94,57,68,63,106,81,92,111]
    W=[(x-y,2*y-z) for x,y,z in zip(H[::2],H[1::2],H[2::2])]
    assert W==[(-43,131),(-11,73)]*2
    y=H[-1]-W[0][0]
    z=2*y-W[0][1]
    assert y==154 and z==177 and y%11==0 and not unit_square(-H[-1]*z,11)
    assert history(H[0],W*2)==1
    print('genuine 2-copy heads',H,'cannot continue through',y,z,'mod 11')


if __name__=='__main__':
    tests()
    nested()
    actual()
