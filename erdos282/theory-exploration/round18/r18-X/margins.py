# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Exact worst-case margins; not a numerical implementation of the Subspace Theorem."""
from fractions import Fraction as F
from math import factorial
if not __debug__:raise RuntimeError("assertions required")
eta=F(1,10**14)
invL=F(1,10**16)
d=1680
mesh=F(1,10**8)
eps=F(1,10**7)
m=2+eta/2
assert eta*m<21*eta/10 and m*m<5
assert 2*(2+eta+2*invL)<5 and m*(2+eta)+2*invL<5
B=10*eta
G=F(1,4)-3*invL-eta/2-eta*m-eta*m*m/2
assert G>F(24,100)
assert 40*(5+B)<320
assert 4*200<=1000
rounding=4*(2*80*mesh/4+eps)
assert rounding==F(2,10**6)
first=F(320,d)+40*B-F(24,100)+rounding
second=max(-(F(24,100)-40*B)/i+40*B+eps+rounding for i in range(2,d+1))
assert max(first,second)<-1000*eps
assert F(149,100)**100>10**15
assert d*320+d*8*invL<10**6<eps*10**15
assert (5*10**8+2)**2*1681**4<10**32
assert factorial(d)<10**(4*d) and 8*10**7<1000*10**16
assert 10**12*2**(3*d)*d**12*10**28*140**3<10**1650
assert 1650+32<2000 and 2+2000+2004*1681<4000000
print("PASS: exact log budgets per L",first,second,"target",-1000*eps)
print("PASS: mesh, forms, cover, reset, powers and index spacing")
