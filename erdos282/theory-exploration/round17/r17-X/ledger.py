# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Check raw divisibility budgets before applying any asymptotic exclusions."""
from math import gcd,lcm,prod,isqrt
if not __debug__:raise RuntimeError('assertions required')
def check(M,V):
    m=[];s=[];t=[]
    for _ in range(9):
        n=isqrt((M*M-1)//V)+1
        if n*n*V==M*M:return 0,0
        g=gcd(M,n)
        m.append(M);s.append(M//g);t.append(n//g)
        M=lcm(M,n);V=t[-1]**2*V-s[-1]**2
        assert V>0
    # start at cut 1: debit 0 is the incoming one; h is local 0.
    n=lost=0
    for h in range(1,5):
        for j in (h,h+1):
            old=[s[0]]+[t[a] for a in range(1,j) if (j-a)%2==0]
            assert m[j]%prod(old)==0
            left=lcm(prod(old),s[j])*t[j]
            assert m[j+2]%lcm(left,s[j+2])==0
            losses=prod(gcd(a,b) for a in old for b in (s[j],s[j+2]))
            losses*=gcd(s[j],s[j+2])*gcd(t[j],s[j+2])
            raw=prod(old)*s[j]*t[j]*s[j+2]
            assert m[j+2]*losses%raw==0
            n+=1;lost+=int(raw>m[j+2])
        old=prod(t[a] for a in range(h,-1,-2) if a>=1)
        assert m[h+4]%lcm(lcm(old,s[h+2])*t[h+2],s[h+4])==0
        z=[s[h-1],s[h],s[h+2],s[h+3]]
        assert m[h+3]%lcm(*z)==0
        assert m[h+3]%lcm(lcm(s[h-1],s[h+1])*t[h+1],s[h+3])==0
    return n,lost
def main():
    results=[check(M,V) for M in range(12,125) for V in range(2,min(120,1+(M*M-1)//49))]
    n=sum(a for a,b in results);lost=sum(b for a,b in results)
    assert n and lost
    print('PASS: starts',len(results),'long-run charges',n,'would exceed history without overlaps',lost)
if __name__=='__main__':main()
