# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent arithmetic checks of R85-O.  Run with python3 -B audit.py."""
from fractions import Fraction
from itertools import product
from math import gcd

ODD=range(1,8,2)


def eps(x): return (x%4)//2
def lam(x): return -1 if x%8 in (3,5) else 1
def sign(x): return 1-2*(x%2)


def jac(a,b):
    assert b>0 and b%2
    result=1
    p=3
    while p*p<=b:
        if b%p==0:
            t=pow(a,(p-1)//2,p)
            while b%p==0:
                b//=p
                result*=t if t<2 else -1
        p+=2
    if b>1:
        t=pow(a,(b-1)//2,b)
        result*=t if t<2 else -1
    return result


def compare():
    n=0
    for x,v,h,t in product(range(1,64,2),range(1,64,2),ODD,(0,1)):
        if (v+x)%4 or gcd(v,x)!=1:continue
        b=h+8*((pow(2,t)*x-h)*pow(8,-1,v)%v)
        j=jac(v<<t,b)
        assert jac(v,x)==j*(lam(h)*lam(v))**t*sign(eps(v)*eps(h))
        n+=1
    k=0
    for a,b,D in product(ODD,ODD,range(1,97)):
        h=(D&-D).bit_length()-1
        d=D>>h
        # Compare two odd integers, each 1 mod d, with the prescribed 2-parts.
        y,z=[1+d*((t-1)*pow(d,-1,8)%8) for t in (a,a+2*b)]
        assert jac(D,y)*jac(D,z)==sign(eps(d)+h*(1+eps(a)+eps(b)))
        k+=1
    print('comparisons',n,k)


def bits():
    seen=0
    for free_even,free_odd in product((0,2),(1,3)):
        allowed={free_even,free_odd}
        for a in product((0,1),repeat=12):
            if any(not t and i%4 not in allowed for i,t in enumerate(a)):continue
            changes=[x!=y for x,y in zip(a,a[1:])]
            assert all(sum(changes[i:i+3])<3 for i in range(9))
            assert all(sum(changes[i:i+4])<=2 for i in range(7)
                       if i%4 not in allowed and (i-1)%4 not in allowed)
            seen+=1
    print('bits',seen)


def dyadic():
    n=q=r=0
    gates=set()
    for H,x,u,p in product(ODD,ODD,range(1,129),(0,1)):
        m=x-u
        vprev=(4*p-x)%8
        h=(u&-u).bit_length()-1
        U=u>>h
        eta=eps(H)
        for v in ODD:
            if (v-x)%(4 if m%2 else 8):continue
            incoming=lam(vprev)*sign(eta*eps(vprev))
            nxt=lam(v)*sign(eta*eps(v))
            if incoming*sign(eps(x))!=nxt:continue
            n+=1
            if not m%2:
                assert p==(eps(x)+eta)%2
                if incoming!=lam(u)*sign(eps(u)*(eps(x)+eta)):continue
                assert m%8!=4 and (m%4!=2 or (m-2*H)%8==0)
                q+=1
            if (eps(vprev*U)-h*(1+eps(x)+eps(H)))%2:continue
            if m%2 and (eps(v*U)-h*(1+eps(m)+eps(H)))%2:continue
            assert ((m-2*H)%8==0) != ((u-2*H)%8==0)
            gates.add((m%2,H))
            r+=1
    assert len(gates)==8
    print('dyadic wheel, even m, gate',n,q,r)


def witness():
    V=(7,25,11,5)
    C=[Fraction(n,255) for n in (1577,2483,1517,1223)]
    assert all(4*(c-2)-V[i]==C[(i+1)%4] for i,c in enumerate(C))
    X=247
    H=(X-C[0])/32
    assert H==Fraction(1919,255) and (H.numerator-H.denominator)%8==0
    bad=[]
    residues=[]
    b=1
    M=2**24
    for i in range(12):
        m=X-2
        v=V[i%4]
        z=4*m-v
        assert lam(X)==-lam(V[(i-1)%4]) and lam(z)==sign(eps(X))*lam(X)
        assert (z+X)%4==0 and m%2==1
        residues.append(X%8)
        a=(b+2*m)*pow(X,-1,M)%M
        t=b*a%M
        M//=2
        c=((t+z)//2)*pow(m,-1,M)%M
        assert a%2 and c%2 and (2*m*c-t-z)%(2*M)==0
        b=t*c%M
        if v==25 and m%3==0:
            assert 2*v%3==2
            bad.append(i)
        X=z
    assert len(bad)==1 and residues==[7,5,3,1]*3
    print('formal residue cycle',residues[:4],'blocked at i',bad)


if __name__=='__main__':
    compare()
    bits()
    dyadic()
    witness()
