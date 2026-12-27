# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Log-scale scheduling and exact finite examples with a large surviving prime."""
from fractions import Fraction as F
from math import prod
if not __debug__:raise RuntimeError()
def schedule(P,U,items,events):
    # items: distinct tracked primes with initial exponents
    w=prod(p**v for p,v in items.items())
    m=w
    y=F(2*P);initial=y;factor=F(1);count=0
    while w**3*P>U**6:
        assert len(items)>1 and events
        p,h1=events.pop(0)
        h=items[p];s=min(z for z in items if z!=p)
        assert h>h1>=0
        f=F(2,p**(2*h-h1))
        assert f<=F(2,25)
        assert s**3<=P or len(items)==2 and s<=U
        assert (s**3<=P or (s*w)<=U**2*p**h)
        # Use the actual shifted allowance, not the unshifted bound.
        y=(y+3*p*s)*f
        factor*=f
        assert (y-initial*factor)**3<=343*P
        w//=p**(h-h1)
        if h1:items[p]=h1
        else:del items[p]
        count+=1
    assert (y-initial*factor)**3<=343*P
    print('P',P,'initial mass',m,'stop mass',w,'losses',count,'peak upper end',round(float(y),5))
for n in (12,48,96,192):
    b=F(1,3)
    assert 1-2*(sum(b/2**i for i in range(1,n+1)))==F(1,3)+F(2,3*2**n)
    for j in range(n//3,2*n//3+1):
        b=F(j,n)
        for i in range(n//3+1):
            h=F(i,n)
            # two live primes, the small one has full mass P^h
            assert min(1-2*b+2*h,b-h)<=F(1,3)
print('log-scale thresholds OK')
schedule(1009**3,10007,{5:3,7:2,11:1,10007:1},[(5,2),(5,0),(7,0),(11,0),(10007,0)])
schedule(1031**3,2003,{5:3,7:2,11:1,2003:1},[(2003,0),(7,1),(7,0),(11,0),(5,0)])
