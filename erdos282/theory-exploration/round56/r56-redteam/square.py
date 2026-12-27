# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Independent gap test via integer common denominator and forward greedy replay."""
from math import gcd,lcm,isqrt
from fractions import Fraction as F
from collections import Counter
if not __debug__:raise RuntimeError()
tails=((5,13,65),(10,26,130),(13,34,442),(58,338,4901))
for n,m,N in tails:
    L=lcm(*range(2,n),n,m,N)**2
    coins={t:L//(t*t) for t in list(range(2,n))+[n,m,N]}
    assert all(coins[t]*t*t==L for t in coins)
    c=Counter();sf=[]
    def walk(v,z):
        # Either start here if no smaller root fits, or choose previous i;
        # all intermediate roots must fail. Checking the largest skipped suffices.
        j=v[0]
        if j==2 or z<coins[j-1]:
            rem=z;word=[]
            for t,ticket in coins.items():
                if rem>=ticket:word.append(t);rem-=ticket
            assert not rem and tuple(word)==v
            q=L//gcd(L,z)
            c['total']+=1
            if all(q%(i*i) for i in range(2,59)):
                # each prime of L is <=58
                sf.append((str(F(z,L)),v))
        for i in range(j-1,1,-1):
            if i+1<j and z>=coins[j-1]:break
            walk((i,)+v,z+coins[i])
    v=(n,m,N)
    walk(v,sum(coins[i] for i in v))
    assert c['total']=={5:8,10:26,13:42,58:615}[n]
    print(n,c['total'],sf)
    assert [x for x,_ in sf]=={5:['3/65'],10:['17/65'],13:['3/442'],58:[]}[n]
    for p in range(2,59):
        while L%p==0:L//=p
    assert L==1
c=Counter()
for n in range(5,37):
    for m in range(n+1,150):
        for N in (m+1,2*m,3*m,7*m,11*m,13*m,5*n*m,2*n*m, n*m,n*m//2,n*m//3,n*m//4,n*m//5, n*m//6):
            if N<=m:continue
            t=F(1,m*m)+F(1,N*N)
            x=t+F(1,n*n)
            if x*(n-1)**2>=1 or t*(m-1)**2>=1:continue
            q=x.denominator;w=q//gcd(q,n*m)
            z=F(n*m,N);s=z.numerator
            J=n*(x*(n*n+z*z)-1)
            X=int(w*w*J);Z=int(w*w*z)
            E=X*X+Z*Z
            Y=F(w**3*m)*(J*J+z*z)/(n*n+z*z)
            assert X==w*w*J and Z==w*w*z and Y.denominator==1
            Y=int(Y)
            assert 0<X<7*w*w and E%Y==0 and w*X**3%s==0
            assert X*n==(E//Y)**2+(w*z)**2 and E*m==w*Y*(n*n+z*z)
            c['triples']+=1
            if X**3%s:c['w needed in sample']+=1
            if w*X**2%s:c['cube needed in sample']+=1
print(c)
