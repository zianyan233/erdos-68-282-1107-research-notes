# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Run python3 -B audit.py. No candidate trajectory is asserted."""
from fractions import Fraction as Q
from itertools import product
from math import gcd


def jac(a,n):
    """Euler's criterion with trial division."""
    assert n>0 and n%2
    y,p=1,3
    while p<=n:
        if n%p==0:
            s=pow(a,(p-1)//2,p)
            y*=s if s<=1 else -1
            n//=p
        else:p+=2
    return y


def sign(x):return (-1)**(x%2)
def eps(x):return x%4//2
def lam(x):return 1 if x%8 in (1,7) else -1


def check_characters():
    n=0
    for w in range(-21,22):
        if not w:continue
        lookup={}
        for z in range(-401,402,2):
            if gcd(z,w)!=1:continue
            s=jac(w,abs(z))*(-1 if w<0 and z<0 else 1)
            assert lookup.setdefault(z%(8*abs(w)),s)==s
            n+=1
    k=0
    for x,v in product(range(1,50,2),repeat=2):
        if gcd(x,v)!=1 or (x+v)%4:continue
        for t,j in product((0,1),(-5,-2,0,1,4)):
            z=(x<<t)+(2*j+t)*v
            H=z%8
            J=jac(v<<t,abs(z))
            assert jac(v,x)==J*(lam(H)*lam(v))**t*sign(eps(v)*eps(H))
            k+=1
    print('signed characters, comparisons',n,k)


def bit(i):
    # 00 is an allowed join of reversed and forward Thue-Morse halves.
    return bin(i if i>=0 else -1-i).count('1')%2


def triple(i):
    return ((0,-1,5),(1,4,3))[bit(i)]


def block(i):return tuple(bit(j) for j in range(i-3,i+4))


def pair(i):
    e,d,v=triple(i)
    return 2**(1+e),2*d+v,1+e


def matching():
    checks=[]
    for M in (3,5,7,9,11,13,15,17):
        front,back={},{}
        x,y=157%M,157%M
        u=h=0
        for i in range(1<<14):
            front.setdefault((block(i),x,u),i)
            back.setdefault((block(-i),y,h),i)
            a,d,s=pair(i)
            x=(a*x-d)%M
            u=(u+s)%2
            a,d,s=pair(-i-1)
            y=(y+d)*pow(a,-1,M)%M
            h=(h-s)%2
        assert front.keys()==back.keys()
        checks.append(len(front))
    print('two-sided permutation/window matches',checks)


def centers():
    x={0:Q(157)}
    f={0:0}
    for i in range(1,65):
        a,d,s=pair(i-1)
        x[i]=a*x[i-1]-d
        f[i]=f[i-1]+s
        a,d,s=pair(-i)
        x[-i]=(x[1-i]+d)/a
        f[-i]=f[1-i]-s
    # Both centers calculated directly from their (truncated) sums.
    C={i:sum(Q(pair(k)[1],2**(f[k+1]-f[i])) for k in range(i,64))
       for i in range(-64,64)}
    Z={i:-sum(2**(f[i]-f[k+1])*pair(k)[1] for k in range(-64,i))
       for i in range(-64,64)}
    for i in range(-64,64):
        assert x[i]-C[i]==Q(2)**f[i]*(x[0]-C[0])
        assert x[i]-Z[i]==Q(2)**f[i]*(x[0]-Z[0])
    delta=int(x[0])-Z[0]
    r=(delta&-delta).bit_length()-1
    h=(delta>>r)%8
    for i in range(-64,-8):
        b=x[i]*Q(2)**(-f[i]-r)
        assert b.denominator==1 and int(b)%8==h
        e,d,v=triple(i)
        y=x[i]*(1<<e)-d
        c=y*Q(2)**(-f[i]-e-r)
        assert c.denominator==1 and int(c)%8==h
        assert (b-c)%(16*d)==0
        assert (c-x[i+1]*Q(2)**(-f[i+1]-r))%(16*v)==0
    print('truncated centers at 0, r, H mod 8',C[0],r,h)


def phase():
    # Two identical observed blocks starting two pairs apart, opposed S.
    n=0
    for H,z,t0,u0,x0 in product((1,3,5,7),(-1,1),(0,1),(0,1),(1,3)):
        for word in product((0,1),repeat=5):
            t,u=t0,u0
            s=z
            ok=True
            for i in range(6):
                x=(-1)**i*x0
                def val(bit,v):
                    return (lam(v)*lam(H))**bit*sign(eps(v)*eps(H))
                V=[v for v in range(1,8,2) if (v+x)%4==0
                   and val(t,v)==s and val(u,v)==-s]
                if not V:
                    ok=False
                    break
                assert all(lam(v)==-lam(H) for v in V)
                if i<5:
                    t^=word[i]^1
                    u^=word[i]^1
                    s*=sign(eps(x))
            if ok:
                assert all(a!=b for a,b in zip(word,word[1:]))
                n+=1
    assert n>0
    print('opposed blocks',n)


if __name__=='__main__':
    check_characters()
    matching()
    centers()
    phase()
