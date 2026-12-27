# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


"""Independent modular and threshold checks for R101-X."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd,lcm,isqrt


def up(n):
    m=1
    d=2
    while d*d<=n:
        v=0
        while not n%d:
            n//=d
            v+=1
        m*=d**((v+1)//2)
        d+=1
    return m*n


def congruences(roots,stats):
    K,M,N=roots
    t=gcd(*roots)
    u=gcd(K,M)//t; v=gcd(K,N)//t; w=gcd(M,N)//t
    a=K//(t*u*v); b=M//(t*u*w); c=N//(t*v*w)
    L=lcm(*roots)
    C=sum((L//x)**2 for x in roots)
    pair=[gcd(x*x,C) for x in [u,v,w]]
    F0=gcd(L*L,C)//(pair[0]*pair[1]*pair[2])
    assert t%up(F0)==0
    stats['triple']+=1
    if gcd(F0,pair[0]*pair[1]*pair[2])>1:
        stats['shared prime']+=1
    for x,y,z,p,q,s,F,G,H in ((u,v,w,c,b,a,*pair),(v,w,u,b,a,c,pair[1],pair[2],pair[0]),(w,u,v,a,c,b,pair[2],pair[0],pair[1])):
        J=F0*G*H
        R=z*q; S=y*s
        assert gcd(R,S)==1 and (R*R+S*S)%F==0
        h=up(F)
        assert x%h==0
        U=x//h
        lead=h*h//F*(q*s)**2
        const=(R*R+S*S)//F
        assert gcd(U,p)==gcd(U*lead*p,J)==1
        assert (lead*U*U+const*p*p)%J==0
        assert (lead*U*U+const*p*p)*F==C
        if J>1:
            slope=U*pow(p,-1,J)%J
            assert (lead*slope*slope+const)%J==0
            stats['product-modulus slope']+=1
        if gcd(F,J)>1:
            stats['coefficient overlap']+=1
        if gcd(F0,G*H)>1:
            stats['repeated modulus prime']+=1
        f=F//h
        d=(R*R+S*S)//(f*f)
        assert d*f*f==R*R+S*S and gcd(f,S)==1
        assert not (R*R-d*f*f)%(S*S)


def primitive_squares():
    groups=defaultdict(list)
    for S in range(1,40):
        for R in range(S+1,220):
            if gcd(R,S)>1:continue
            for f in range(1,isqrt(R*R+S*S)+1):
                d,m=divmod(R*R+S*S,f*f)
                if m:continue
                slope=R*pow(f,-1,S*S)%(S*S)
                assert (slope*slope-d)%(S*S)==0
                groups[(S,d,slope)].append((R,f))
    count=0
    for (s,_,_),group in groups.items():
        for (r,f),(R,F) in combinations(group,2):
            assert abs(r*F-R*f)>=s*s
            assert not (r*F-R*f)%(s*s)
            count+=1
    assert count
    print("Pell spacing comparisons",count)


def thresholds():
    for D in (Q(0),Q(1,54)):
        T=Q(31,36)+D/2
        k=Q(4,9);m=Q(2,3)
        a=T-(m+1)/2
        b=T-(k+1)/2
        assert a>D and b>=1-T and a+b>4*D
        assert 2*a+b-(1-T)-4*D==Q(1,18)-2*D>0
        assert 6*D<Q(47,216)
        assert 4*D<Q(5,54)
        assert (2*(Q(5,6)+2*D)+2*k-D)/3==Q(23,27)+D<=Q(47,54)
        assert (116+27*D)/135<Q(47,54)
    print("thresholds exact",Q(47,54))


if __name__=="__main__":
    stats=Counter()
    for roots in combinations(range(1,57),3):
        congruences(roots,stats)
    for k,m,n,t in product([1,2,5],[3,7,11],[5,13,25,29,41],[2,5,13,25,29]):
        if len({k,m,n})==3:
            congruences(sorted(x*t for x in [k,m,n]),stats)
    # 5 divides both F_0 and the top pair factor: 26*b**2+1 == 0 mod 125.
    for b in (32,93,218,407):
        congruences((5,25,25*b),stats)
    print(dict(stats))
    assert stats['coefficient overlap'] and stats['repeated modulus prime']
    primitive_squares()
    thresholds()
