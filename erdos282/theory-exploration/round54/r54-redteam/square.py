# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Rational corner checks, actual reduced trajectories, and the lost sqrt(a) in the draft."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd,isqrt
from collections import Counter
if not __debug__:raise RuntimeError()
eps=F(1,10**13)
# constraints p x + q y <= r
ineq=[(-1,0,0),(0,-1,0),(-1,2,1),(-1,-2,-1+2*eps),(7,4,F(7,2)+18*eps)]
def vertices(H):
    for (p,q,r),(a,b,c) in combinations(H,2):
        z=p*b-q*a
        if z:
            x,y=F(r*b-c*q,z),F(c*p-r*a,z)
            if all(i*x+j*y<=k for i,j,k in H):yield x,y
v=set(vertices(ineq))
assert v
for x,y in v:
    assert x<F('.301') and F(5,6)+x/3+y/6<F('.995') and 3*x/4+5*y/4<F('.995')
w=set(vertices(ineq+[(6,3,F(3,2)+18*eps)]))
assert w
for x,y in w:
    assert x<=5*eps and F('.5')-4*eps<=y<=F('.5')+6*eps
assert (F('.058')-F('1.127')/21)/2**19>F('7e-9')
assert F('1.081')<F('.749999')*F('1.5')-21*F('.002')
assert F('.750001')*F('1.5')+F('.00015')+21*(F('.058')-F('.059')+F('.0001'))<F('1.127')
print('corner vertices',len(v),len(w))
cnt=Counter()
for q in range(17,500):
    for a in range(1,(q-1)//16+1):
        if gcd(a,q)!=1:continue
        x=F(a,q);rs=[]
        for i in range(4):
            if not x:break
            n=isqrt((x.denominator-1)//x.numerator)+1
            rs.append(n)
            x-=F(1,n*n)
        if len(rs)<3:continue
        n,m,l=rs[:3]
        u=a*n*n-q;d=u*m*m-q*n*n
        assert m==isqrt((q*n*n-1)//u)+1 and l==isqrt((q*n*n*m*m-1)//d)+1
        assert d*(l-1)**2<q*n*n*m*m<=d*l*l
        assert a**4*u**2*d*d*l**4<=(4*q)**8
        cnt['t2']+=1
        if len(rs)==4:
            assert a**8*u**4*d*d*(d*l*l-q*n*n*m*m)*rs[3]**4<=(4*q)**16
            cnt['t3']+=1
print(cnt)
