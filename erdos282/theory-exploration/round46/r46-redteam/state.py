# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Compare direct reduced fractions with truncated local updates and the final lcm deficit."""
from math import gcd,isqrt,lcm,prod
from fractions import Fraction as F
from collections import Counter
if not __debug__:raise RuntimeError()
C=Counter()
def v(n,p):
    e=0
    while n%p==0:n//=p;e+=1
    return e
def test(x,ns):
    C['words']+=1
    q=x.denominator;M=q;B=q;loss=1
    P=(2,3,5,7,11,13,17,19,23,29,31,37,41)
    E={p:max([v(q,p)]+[2*v(n,p) for n in ns]) for p in P}
    # Store the negative p-adic digits only.
    T={p:p**E[p] for p in P}
    val={p:(x.numerator*(T[p]//p**v(q,p))*pow(q//p**v(q,p),-1,T[p]))%T[p] for p in P}
    prefix=0
    for n in ns:
        prefix+=1
        S=x-F(1,n*n);b=S.denominator
        a=lcm(B,n*n)
        assert a%b==0
        k=a//b;loss*=k
        C['drops']+=int(k>1)
        C['gross only']+=int(k==1 and gcd(B,n)>1)
        old=M//B
        M=lcm(M,n*n)
        assert M%b==0 and old*k%(M//b)==0 and loss%(M//b)==0
        C['recovered']+=int(old*k>M//b)
        for p in P:
            e=v(n,p);t=T[p]
            last=E[p]-v(gcd(t,val[p]),p)
            assert last==v(B,p)
            # Deliberately use only the root residue to precision 3e.
            if e:
                u=(n%(p**(3*e)))//p**e
                val[p]=(val[p]-pow(u,-2,p**(2*e))*(t//p**(2*e)))%t
            after=E[p]-v(gcd(t,val[p]),p)
            assert after==v(b,p) and max(last,2*e)-after==v(k,p)
            C['local steps']+=1
        x=S;B=b
for q in (27,32,49,64,72,120,127,169,625,1009):
    for a in range(1,16*q//25+1):
        if gcd(a,q)>1:continue
        y=F(a,q);s=y;word=[]
        for _ in range(10):
            if s==0:break
            n=max((word[-1] if word else 0)+1,isqrt((s.denominator-1)//s.numerator)+1)
            if n>q**3:break
            word.append(n);s-=F(1,n*n)
        test(y,word)
        test(1+y,[1]+word)
        C['ended']+=int(not s)
assert min(C.values())>0 and C['recovered']>0 and C['ended']>0
print(C)
