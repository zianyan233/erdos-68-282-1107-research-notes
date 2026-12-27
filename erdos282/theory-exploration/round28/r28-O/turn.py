# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Third-center additional density after a descent into equal jumps."""
from math import gcd,isqrt
from collections import Counter
if not __debug__:raise RuntimeError()
def sq(v):return v>=0 and isqrt(v)**2==v
def types(d,v):
    a=v*(4*d-3*v)
    b=4*v*(2*d-3*v)
    t=4*v*(3*v-d)
    assert a>0 and b>0 and t<0
    return (sq(a),sq(b),sq(-7*b*t))
for v in (1,3,5,7,9,11,15,25,81):
    result=Counter(types(d,v) for d in range(3*v+2,100003,2))
    print(v,'total',sum(result.values()),'D2 lost',sum(w for (i,j,k),w in result.items() if i),
          'D3 lost',sum(w for (i,j,k),w in result.items() if j or k),
          'both lost',[d for d in range(3*v+2,100003,2) if (lambda c:c[0] and any(c[1:]))(types(d,v))][:8])
