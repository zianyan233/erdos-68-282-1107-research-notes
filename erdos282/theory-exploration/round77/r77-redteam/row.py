# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from fractions import Fraction as F
from math import gcd,isqrt
if not __debug__:raise RuntimeError
def check(p,r,l):
    z=F(p*p,r*r)+2;Z=p*p+2*r*r
    C=F(l*r**9,2*Z)
    n=C*z*(z+1)/2;m=C*z*(z+2)*(z-1)/4;N=m*F(p,2*r)*(z+1)
    if n<5 or any(x.denominator>1 for x in (n,m,N)):return
    R=1/n**2+1/m**2+1/N**2
    if R*(n-1)**2>=1:return
    assert C<1 and z*z>10
    t=R
    for k in (n,m,N):
        assert isqrt((t.denominator-1)//t.numerator)+1==k
        t-=1/k**2
    assert not t
    Y=4*n.numerator*p
    L=Y//gcd(4*Z,Y)
    d=gcd(l,Z)
    assert (4*d)%gcd(4*Z,Y)==0
    assert R.denominator%(L*L)==0 and L**3>=4*n*n
    assert R.denominator*64>=r**10*p**8*(l//d)**2
    assert (2*n/z)**2==n*n-1/R
    assert N*N/m**2==(z+1)**2*(z-2)/4
    return R
rows=0;seen=set()
for r in range(1,6):
    for p in range(r+1,60*r**5+1 if r==1 else 25*r**5,1 if r==1 else r**4):
        if gcd(r,p)>1:continue
        Z=p*p+2*r*r
        for l in set(range(1,40))|{Z,2*Z//3,2*Z//r**9,2*Z//r**9-1}:
            if l<=0:continue
            R=check(p,r,l)
            if R is None:continue
            assert R not in seen
            seen.add(R);rows+=1
for T in (32,64,128):
    block={check(p,1,l) for p in range(T,2*T) for l in range(T*T//16,T*T//8+1,16)}
    assert None not in block and len(block)==T*(T*T//256+1)
    print('lower blocks',T,len(block))
print('distinct valid rows',rows)
