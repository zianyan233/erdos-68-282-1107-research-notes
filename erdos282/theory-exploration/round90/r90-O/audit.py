# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent arithmetic checks. Does not attempt to verify a deep external input."""
from math import gcd
from collections import Counter,defaultdict


def v(n,p):
    if not n:return 10**9
    t=0
    while n%p==0:n//=p;t+=1
    return t


def finite(x,b,n):
    R=[]
    for i in range(n):
        if x==1:break
        a=(b+x-1)//x
        if not a%2:a+=1
        r=x*a-b
        g=gcd(r,b*a)
        R.append((x,b,r,g))
        x,b=r//g,b*a//g
        assert gcd(x,b)==1
    return R


def critical():
    count=Counter();high=Counter();maximum=0
    for a in range(2,41):
      for b in range(3*a+1,3*a+201):
        if b%2==0 or gcd(a,b)!=1:continue
        R=finite(a,b,7)
        for i,(x,t,r,g) in enumerate(R):
            U,V=-r*r,4*x*g
            u=U+(2*t+r)**2
            for j in range(i+1,len(R)):
                y,c,s,f=R[j]
                L=j-i
                assert c*V==u
                N=U+s*V
                assert N%x==pow(-r*r,1<<(L-1),x)
                assert N!=0 and (u-U)%(2*t+r)**2==0
                for p in (2,3,5,7,11):
                    if c%p==0:continue
                    cost=min(2*v(2*t+r,p),v(y,p))
                    assert N%(p**cost)==0
                    count[p]+=1
                    high[p]+=int(cost>0)
                    maximum=max(maximum,cost)
                U,u,V=U*(U+s*V),u*(u+s*V),y*f*V*V
    print('displacements',dict(count),'positive costs',dict(high),'max',maximum)
    assert min(high.values())>0


def balls():
    count=0
    for p in (2,3,5,7):
        for x in range(2,20):
            q=v(x,p)
            h=q+(4 if p==2 else 2)
            m=p**h
            for r in range(1,2*x):
                if gcd(r,x)!=1:continue
                G=defaultdict(list)
                for b in range(m):
                    if b%p==0:continue
                    G[b*(b+r)%m].append(b)
                for C in G.values():
                    for u in C:
                        W=min(v(2*u+r,p),h)
                        for e in (max(0,h-W),(h+1)//2):
                            K=p**e
                            assert all((b-u)%K==0 or (b+u+r)%K==0 for b in C)
                            count+=1
    print('pointed inverse-ball tests',count)


if __name__=='__main__':
    critical()
    balls()
