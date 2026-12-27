# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""One compatible family for all isolated negative gaps, including prime powers."""
from math import gcd,lcm
from fractions import Fraction as F
if not __debug__:raise RuntimeError()
def combine(parts):
    M=1;a=0
    for q,b in parts:
        b=F(b)
        z=b.numerator*pow(b.denominator,-1,q)%q
        a+=M*((z-a)*pow(M,-1,q)%q)
        M*=q
    return a
def trial(mod,ds):
    m=lcm(mod,840)
    a=c=1;b=m
    for p in (2,3):
        while b%p==0:a*=p;b//=p
    for p in (5,11):
        while b%p==0:c*=p;b//=p
    def crt(lo,special,normal):
        return combine(((a,lo),(c,special),(b,normal)))
    k=m
    delta=10*k+crt(3,4,4)
    P=delta*k+1;Q=2*P+delta;M=P*Q
    assert gcd(M,m)==1 and 4*(P-1)*Q<P*delta**2<7*(P-1)*Q
    y=-Q*k-1
    assert (M+y)%3==1 and (M+y)%P==0 and (M+y+1)%Q==0
    assert (M+y)%20==0 and delta%140==39 and k%140==0
    digit=[crt(1,2,1),crt(-1,F(-4,3),F(-1,3)),crt(7,F(13,2),3),crt(7,12,F(11,5))]
    # At C=3, f=2 gives b=-6, digit=(-6+2)/3=-4/3.
    for d in ds:
        T=M+d*y;C=T+d-3
        assert T%P==(T+d)%Q==0 and C%12==2
        assert T>P**2+100 and T+d<2*P**2-200
        den=-3%m
        heights=list(range(T-2,C+1,3))+[C-1,C+2,C+5]
        digits=[1]*(len(heights)-5)+digit
        assert len(digits)+1==len(heights)
        for U,V,f in zip(heights,heights[1:],digits):
            assert U%3 and V%3 and gcd(f,m)==1
            assert (U*f-den-V)%m==0
            den=den*f%m
            assert gcd(m,den)==3
    return len(ds)
if __name__=='__main__':
    checked=0
    for mod in [2**30*3**20,5**20*11**18,7**23*13**14,lcm(*range(1,501))]:
        checked+=trial(mod,range(7,308,3))
    print('all gap replays',checked)
