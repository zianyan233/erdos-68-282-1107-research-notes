# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
from fractions import Fraction as F
from math import gcd
H=(19,36,53,64,123,32,53,56)
def x(i):return H[i%8]
for i,d in enumerate(H):
    assert gcd(d,x(i+1))==1 and x(i+1)<2*d and (x(i+1)-d)%2
    if not d%2:
        assert (x(i-1)*x(i+1)+1)%gcd(8,2*d)==0
    for p in (3,7,19,41,53):
        if d%p:continue
        q=p
        while d%(q*p)==0:q*=p
        good=[]
        for lag in (2,3):
            j=i-lag; b=-F(x(j+1),2)
            for k in range(j,i):b=b*(b+x(k+1))/x(k)
            if (b.numerator+x(i+1)*b.denominator)%q==0 and b.denominator%p:good.append(lag)
        assert good
        print(i,q,good)
assert all(d%4==0 for d in H if d%2==0)
print('dyadic gains',4,'divisions',sum((d&-d).bit_length()-1 for d in H))
