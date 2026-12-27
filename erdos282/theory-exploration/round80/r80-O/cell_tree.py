# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Square-class certificates for the inverse trees of a 60-cell."""
from fractions import Fraction as F
from math import isqrt
from cell import WORDS,characters

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

def norm(z,a):
    """For each depth j take the product of the 2^(j-1) child discriminants."""
    assert all(a[1:])
    for j in range(1,len(a)):
        y=F(-a[j-1]**2,4*a[j])
        leading=F(1)
        for t in range(j-1,0,-1):
            y=y*(y+a[t-1])/a[t]
            leading=leading**2/a[t]
        D=(y-z)*((-4*a[j])**(2**(j-1)))/leading
        assert D.denominator==1
        yield D.numerator

def check(items):
    v=[]
    for z,a in items:
        v.extend(norm(z,a))
    B=[1]
    for d in v:
        C=[b*d for b in B]
        assert not any(n>=0 and isqrt(n)**2==n for n in C),(items,v)
        B+=C
    return v

def q(d):
    P=F(0)
    for _ in range(d):
        P=(1+P*P)/2
    return P

def branch(W,i,depth):
    assert i>=depth and i+1<len(W)
    return W[i]-W[i+1],tuple(W[i-r]-W[i] for r in range(depth+1))

def split(W,i,ds):
    """Split all rational branches and retain a specified positive depth on each."""
    def walk(z,a):
        D=a[0]**2+4*a[1]*z
        if D>=0 and isqrt(D)**2==D:
            assert D and (isqrt(D)-a[0])%2==0
            return sum((walk((-a[0]+s*isqrt(D))//2,a[1:]) for s in (-1,1)),[])
        return [(z,a)]
    j=W[:i].index(W[i]) if W[:i].count(W[i])==1 else max(k for k in range(i) if W[k]==W[i])
    R=walk(*branch(W,i,i-j-1))
    assert len(R)==len(ds) and all(len(a)>d for (z,a),d in zip(R,ds))
    return [(z,a[:d+1]) for (z,a),d in zip(R,ds)]

def audit():
    for k,w in enumerate(WORDS[1:],1):
        W=w+(56,)
        centers={h for h,c in characters(w)}
        seen=set()
        for i in range(3,9):
            if W[i] in centers-seen:
                check([branch(W,i,3)])
                seen.add(W[i])
        assert centers==seen and len(seen)>=5
        print("nonzero",k,sorted(seen),"lower weight",float(len(seen)*q(3)))

    W=WORDS[0][:-1]+WORDS[0]+(56,)
    cases={53:[branch(W,16,7)],
           56:split(W,15,(3,2,3)),
           59:split(W,10,(1,1,1))+split(W,14,(2,2)),
           61:[branch(W,12,7)],
           62:[branch(W,11,4)]}
    for h,forest in cases.items():
        v=check(forest)
        print(h,forest,'rank',len(v))
    s=2*q(7)+q(4)+q(3)**2*q(2)+1-(1-q(1)**3)*(1-q(2)**2)
    assert s>F(3151,1000) and 5*q(3)>s
    print("weight",s,float(s))
    return cases

if __name__=="__main__":
    audit()
