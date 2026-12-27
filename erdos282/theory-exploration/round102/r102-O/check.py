# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Finite red team for the two displacement tests and output-root covers."""
from math import gcd,prod,comb
from collections import defaultdict
from itertools import product

def seq(A,b,n):
    for _ in range(n):
        if A==1:break
        d=(b+A-1)//A
        if not d&1:d+=1
        r=A*d-b
        g=gcd(r,b*d)
        assert 0<r<2*A and g==gcd(r,b*b)
        yield A,b,r,g
        A=r//g
        b=b*d//g

def val(x,p):
    assert x
    k=0
    while x%p==0:k+=1;x//=p
    return k

def test():
    primes=[2,3,5,7,11,13,17,19,23]
    words=defaultdict(set)
    lag=critical=choices=0
    for A in [3,5,8,11,13,16,23]:
        for start in range(3*A+1+(A%2),6000,2):
            if gcd(A,start)>1:continue
            w=list(seq(A,start,6))
            num=den=1
            for i,(x,b,r,g) in enumerate(w):
                choices+=1
                den*=x*g
                num*=2*b+r
                cand=tuple((u,d,t) for u,h,d,t in w[:i+1])
                p0=prod(t for u,d,t in cand)
                assert p0*(r//g)<2**(i+1)*A
                for p in primes:
                    W=val(2*b+r,p)
                    if p!=2:
                        assert val(g,p)>=min(W,val(r,p))
                    if W>=2:critical+=1
                    J=val(den,p)-val(num,p)
                    for d in range(1,min(4,J)+1):
                        words[cand,p,d].add(start%(p**d))
                # Both unscaled displacement inequalities and the distinguished
                # extreme-term identity for all interior pairs.
                u=-r*r;v=4*x*g
                for j,(y,c,f,h) in enumerate(w[i+1:]):
                    lag+=1
                    assert (2*u+f*v)%gcd((2*b+r)**2,2*c+f)==0
                    assert (u+f*v)%gcd((2*b+r)**2,y)==0
                    if x>2:
                        for a in [1,2]:
                            assert (a*u+f*v)%x==a*pow(-r*r,2**j,x)%x!=0
                    u,v=u*(u+f*v),y*h*v*v
    assert all(len(S)<=2**len(key[0]) for key,S in words.items())
    print('rows',choices,'critical prime-orders >=2',critical,'lag tests',lag)
    print('distinct prefix/place/depth buckets',len(words),
          'maximum observations by n', [max((len(S) for k,S in words.items()
                                            if len(k[0])==n),default=0) for n in range(1,7)])
def simplex():
    # Stars and bars evaluated independently by extending one prime at a time.
    from functools import lru_cache
    @lru_cache(None)
    def lists(m,c):
        if not c:return 1
        return sum(lists(m-j,c-1) for j in range(m+1))
    for m,c in product(range(34),range(1,60)):
        assert lists(m,c)==comb(m+c,c)
    print('array budget checks',34*59)
if __name__=='__main__':
    test()
    simplex()

