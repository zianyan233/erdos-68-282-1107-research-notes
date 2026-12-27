# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Finite arithmetic controls; no assertion about termination of the new inputs."""
from fractions import Fraction as Q
from math import gcd
from collections import defaultdict
if not __debug__:raise RuntimeError

def divisors(n):
    return [x for x in range(1,n+1) if not n%x]

def vtwo(n):return n&-n

def triple(a,b,E,F,G):
    assert all(not b%u for u in [E,F,G])
    H=abs(E+F-2*G)//a
    assert H>0 and not H%2
    r,s,t=[H//2*(b//u) for u in [E,F,G]]
    assert vtwo(r)==vtwo(s)==vtwo(t)
    assert abs(Q(1,2*r)+Q(1,2*s)-Q(1,t))==Q(a,b)

def pair(a,b,E,F):
    H=abs(E-F)//a
    r=H*(b//E);t=H*(b//F)
    assert vtwo(r)==vtwo(t)>=2
    assert abs(Q(1,2*r)+Q(1,2*r)-Q(1,t))==Q(a,b)

def tau(n):
    d=2;t=1
    while d*d<=n:
        e=0
        while n%d==0:n//=d;e+=1
        t*=e+1;d+=1
    return t*(1+(n>1))

rows=pairs=triples=0
for b in range(9,851,2):
    D=divisors(b)
    for a in range(2,(b-1)//3+1):
        if gcd(a,b)>1:continue
        n=-(-b//a);n+=not n%2
        r=a*n-b;g=gcd(r,n*b)
        q=tau(n*b//g)*g
        assert q>=len(D)*(2 if gcd(n,b)==1 and tau(n)==2 else 3)
        assert q*a>len(D)*r
        rows+=1
        if not a%2:continue
        seen={}
        for u in D:
            if u%a in seen:
                pair(a,b,u,seen[u%a]);pairs+=1
                break
            seen[u%a]=u
        else:
            for E in D:
                for G in D:
                    F=seen.get((2*G-E)%a)
                    if F and E+F!=2*G:
                        triple(a,b,E,F,G);triples+=1
print('rows / pair controls / proper signed triples:',rows,pairs,triples)
assert pairs*triples

def count(D):
    return sum((x+y)%2==0 and (x+y)//2 in D for x in D for y in D)
D={1,3,5,15};c=count(D)
for n in [17,19,263,5003]:
    assert tau(n)==2 and all(d%n for d in D)
    cnt=defaultdict(int)
    for d in D:cnt[d%n]+=1
    assert max(cnt.values())<=2
    nxt=D|{d*n for d in D}
    z=count(nxt)
    assert 2*c<=z<=2*c+6*len(D)
    D,c=nxt,z
print('integer progression controls:',len(D),c)
