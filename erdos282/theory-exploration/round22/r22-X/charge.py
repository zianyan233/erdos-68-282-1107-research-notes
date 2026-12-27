# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Direct greedy rational prefixes and exact block products."""
from math import gcd, lcm, isqrt
from fractions import Fraction as F
from collections import Counter
if not __debug__:raise RuntimeError("assertions required")
I=(3,7,11,19,23,31,43,47,59,67,71,79,83,103,107)
def part(n,p):
    q=1
    while n%p==0:n//=p;q*=p
    return q
def usable(x,p):
    q=part(x.denominator,p)
    if q==1 or isqrt(q)**2!=q:return 1
    a=x.numerator*(x.denominator//q)
    return q if pow(a,(p-1)//2,p)==1 else 1
def check(bmax=1250):
    cnt=Counter()
    for b in range(17,bmax+1):
        for a in range(1,b//16+1):
            if gcd(a,b)!=1:continue
            x=F(a,b)
            rows=[]
            for j in range(5):
                n=isqrt((x.denominator-1)//x.numerator)+1
                y=x-F(1,n*n)
                if not y:break
                d=gcd(x.denominator,n*n)
                k=lcm(x.denominator,n*n)//y.denominator
                L=R=C=K=1
                for p in I:
                    if x.denominator%p and y.denominator%p:continue
                    l=usable(x,p);r=usable(y,p)
                    L*=l;R*=r;K*=part(k,p)
                    if l==1 and r>1:
                        assert part(x.denominator,p)==part(n*n,p)==r and k%p
                        C*=r;cnt['charges']+=1
                assert d%(C*k)==0 and (L*C)%(K*R)==0
                cnt['payments']+=K>1
                cnt['steps']+=1
                rows.append((L,R,C,K,k,d,n,x.numerator,y.numerator))
                x=y
            for start in range(len(rows)):
                source=rows[start][0];tx=rows[start][7]
                paid=cost=bound=1
                for L,R,C,K,k,d,n,old,new in rows[start:]:
                    paid*=K;source*=C;cost*=k*k*K;bound*=2*n
                    assert source%(paid*R)==0
                    assert cost*R*new<rows[start][0]*tx*bound
                    cnt['blocks']+=1
    assert all(cnt[key]>0 for key in ('charges','payments','blocks'))
    print('PASS: direct square histories',sorted(cnt.items()))
if __name__=='__main__':check()
