# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Independent necessary constraints: leave signs of f, both rise sizes and
all residues at 2,3 free before checking. Synthetic words do not test primality."""
from math import gcd
from itertools import product
if not __debug__:raise RuntimeError
rows=0;out=[]
for j,r in product((1,3),repeat=2):
    for d in range(1,1300,2):
        for f in range(-d,d+1):
            if not f or r*f**4!=9*j**3*(3*(d-j)-f)**2:continue
            rows+=1
            if d>j and abs(f)==d:continue
            # congruence mod 36; check mod 4,9 and orientation
            for B,P,Q in product(range(36),[v for v in range(36) if gcd(v,6)==1],(1,5)):
                A=B+d;C=B+j
                if C%3==0 or (C+r)%3==0:continue
                if C%2==0 and (f*P-3*B)%2:continue
                if (A*P*P-B*P+C-3*B*Q)%9:continue
                if (A*P*P-B*P+C-3*B*Q)%4:continue
                delta=next((v for v in (1,2) if Q*(v*P+f*P*pow(C,-1,3))%3==1),None)
                if not delta:continue
                if (delta==1)==(f>0) and 2*abs(f)>d:continue
                assert j==r==3 and not f%9
                h=f//9
                assert abs(h)>=5 and d==3*(1+h+h*h)
                out.append((d,h));break
assert out and min(out)==(63,-5)
print('integer rows, passed necessary tests, first',rows,len(out),out[:4])
for h,A,B,P in ((-5,166,103,25949),(5,194,101,13499),(-6,221,128,5393),(6,263,134,49571)):
    C=B+3;D=C+3;b=A*P-B;choices=[]
    for a,y in ((A,B),(B,C),(C,D)):
        assert gcd(a,b)==1 and b%2
        n=(b//a+1)|1;choices.append(n)
        assert a*n-b==y and gcd(y,b*n)==1
        b*=n
    assert choices[0]==P and choices[1]%3==0
    Q=choices[1]//3
    assert Q%3==2 and (h*P+1)%C==(3*Q+1)%C==0
    e=(9*h*P-3*B)//C
    assert e*C+3*B==9*h*P and (Q*e+1)%P==0
print('4 exact short odd words, no prime or infinite claim')
# Recheck resets via the original condition on v3(G), testing actual
# denominator orders v_p(b_C) for the additional primes.
resets=set()
for f in (-1,1):
    k=243*(6*f+1)**2
    for u in range(1,27,2):
        for b in (3*5**v*7**w for v,w in product(range(4),repeat=2)):
            g=gcd(b*b,k)
            if (gcd(b,u)**2)%g or g%gcd(b,u):continue
            # C is a unit at p | K; v_p(b_C + K)=v_p(u R).
            if any((b+k)%p!=0 and u%p==0 for p in (3,5 if f==-1 else 7)):continue
            if u%3 or u%9==0:continue
            resets.add(k//g)
assert resets=={27,675,1323}
print('reset overestimate',sorted(resets))
