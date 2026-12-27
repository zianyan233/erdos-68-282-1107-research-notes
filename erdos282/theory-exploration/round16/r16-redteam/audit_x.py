# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Exact-arithmetic adversarial checks. No imports from the research script."""
from fractions import Fraction as Q
from itertools import product
from math import gcd
if not __debug__:raise RuntimeError('assertions required')
def val(x,p):
    assert x!=0
    a=0
    while x%p==0:x//=p;a+=1
    return a
def local():
    count=0;shallow=None
    for p in (2,3,5,7,11,13,17,19):
        for w in range(1,200):
            m=val(w+1,p)
            for q in range(1,26,2):
                k=val(2*q,p)
                v=val(w**(2*q)-1,p) if w>1 else 1000
                if m>k:assert v==m+k
                if 0<m<=k and v>m+k and w>1:shallow=(p,w,q,m,k,v)
                for n in (0,1,2,5,10,1001):
                    assert max(0,m+n-v)>=min(m,n)-k
                    count+=1
    assert shallow is not None
    print("PASS: integer-order stacking tests",count,"shallow exception (p,u,q,m,k,v)",shallow)
    for t in range(2,14):
        for b,c in product(range(1,30,2),repeat=2):
            if gcd(b,c)==1:assert gcd(t**b+1,t**c+1)==t+1
def combinatorial():
    from itertools import combinations
    # Any candidate on length 18/19 has <=3 match edges, and between
    # matches it is forced to alternate. Build whole words by match sets.
    for length in (18,19):
        ok=set()
        for count in range(4):
            for edges in combinations(range(1,length),count):
                for choices in product(range(2),repeat=count+1):
                    w=[0];z=0
                    for j in range(1,length):
                        if j in edges:w.append(w[-1]);z+=1
                        elif j==1 or j-1 in edges:
                            w.append((w[-1]+1+choices[z])%3)
                        else:w.append(w[-2])
                    if any(len(set(w[j:j+3]))!=2 for j in range(length-2)):continue
                    if any(len(set(w[j:j+14]))!=3 for j in range(length-13)):continue
                    for j in edges:
                        prev=[i for i in range(j-1) if w[i]==w[j]]
                        if len(prev)>1:break
                        if prev and j+1<length and w[prev[0]+1]!=w[j+1]:break
                    else:ok.add(tuple(w))
        assert len(ok)==(2 if length==18 else 0)
        print("PASS: match-set reconstruction, length",length,"all first letters",len(ok)*3)
def star():
    # Back-eliminate the original history inequality and at most two
    # leaf charges, with exact rational coefficients. No H/r estimate.
    for h,goal in [(4,Q(1,14)),(6,Q(25,56))]:
        i=h+2
        # 2H_i+4a_i-r_i-a_i-a_(i+1)-2f <= 0
        c=[Q(1 if j%2==0 else -1) for j in range(i)]+[Q(3),Q(-1)]
        d=Q(-1);e=Q(-2)
        for j in reversed(range(i+2)):
            t=c[j]
            m=Q(1,2) if t>=0 else 1
            if t<0 and j in (i+1,h-1):
                c[j-2]-=t;e+=t
            d+=t*m
            for k in range(j):c[k]+=t*m
        assert e<0 and d/(-e)==goal
        print("PASS: star lower bound for length",h+6,goal)
    assert Q(1,2)*Q(3,2)**2-1==Q(1,8)
    assert all(any((r*r-a)%47==0 for r in range(1,47)) for a in (2,17,34))
if __name__=='__main__':local();combinatorial();star()
if __name__=='__main__':
    rem=Q(1,128);m=16
    for root in (12,34,577,332929,192099745):
        assert (root-1)**2*rem<1<root**2*rem and m*m*rem==2
        rem-=Q(1,root*root)
        m=m*root//gcd(m,root)
    print("PASS: 1/128 gives five finite lifts 2; unconditional finite version refuted")
