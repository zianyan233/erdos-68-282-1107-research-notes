# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from fractions import Fraction as F
from math import gcd,isqrt
if not __debug__:raise RuntimeError
A=1280083576;X=A-1;B=A-63;C=B+3;D=C+3
t=2295903123987484244036191082806210529
m=8055166012226213241245912054797969056
assert m==3*A*B*C*D and A>189**4
assert 45*A<63*C
for k in (0,1,2,27,10**4):
    R=F(X,X*(t+k*m*m)-A)
    seq=[]
    for target in (A,B,C,D):
        n=R.denominator//R.numerator+1
        if not n%2:n+=1
        assert F(1,n)<R<F(1,n-2)
        assert not seq or n>seq[-1]
        seq.append(n)
        raw=R.numerator*n-R.denominator
        R-=F(1,n)
        assert raw==R.numerator==target
    L,P,x,d=seq
    Q=x//3
    assert L==t+k*m*m and x==3*Q and P%3==Q%3==2 and gcd(P,Q)==1
    assert gcd(L*P*Q,m)==1
    assert (5*P-1)%C==(x+1)%C==0
    e=(-45*P-3*B)//C
    assert e*C==-45*P-3*B and Q*(P+e)%3==1
    assert P**3<3*Q*(P+e)<3*P*Q and (Q*e+1)%P==0
    if k==0:ref=[z%m for z in seq]
    assert ref==[z%m for z in seq]
for p in [5,7]:
    if m%p:assert (B-1)*(1-B+A*C)%p!=0
assert A*A<4*X*B and B*B<4*A*C
norm=A**4-4*A*A*X*B+16*X*X*A*C
assert isqrt(norm)==5908106528389965160 and isqrt(norm)**2<norm
print('5 scaled words, exact greedy and margins; norm',norm)
# Screen the parity/Jacobi table with 2-adic orders through 15.
table=set()
for e in range(16):
    for f in range(16):
        if bool(e)==bool(f):continue
        for a in (1,3,5,7):
            for b in (1,3,5,7):
                A=a<<e;B=b<<f;s=(A-B)*3%8
                if (1+3*s)%min(2*A&-2*A,8) or (1+s)%min(2*B&-2*B,8):continue
                sign=(-1)**(f+((a-1)*(b-1))//4+f*((a*a-1)//8)+e*((b*b-1)//8))
                table.add((s,B%8,sign%3))
assert table=={(s,b,c) for s,res,c in [(1,(3,7),1),(5,(1,5),1),(5,(3,7),2),
                                     (3,(2,6),1),(7,(0,4),1),(7,(2,6),2)] for b in res}
print('reciprocity residue rows',len(table))
