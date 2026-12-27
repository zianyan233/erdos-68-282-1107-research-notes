# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Screen actual near-branch pairs. This only checks small divisors, not primality of all heights."""
from math import isqrt
from collections import Counter
if not __debug__:raise RuntimeError()
def prime(p):return p>1 and all(p%j for j in range(2,isqrt(p)+1))
ps=[p for p in range(5,401) if prime(p)]
quart={p:any(((2*f*f+f)**2+3)%p==0 for f in range(p)) for p in ps}
c=Counter();examples=[]
for k in range(140,7001,140):
    for u in (39,119):
        for a in range(8*k+u,14*k+1,140):
            P=1+a*k;Q=2*P+a
            if (Q*(P-k)-1)%3!=1 or not 4*(P-1)*Q<P*a*a<7*(P-1)*Q:continue
            c['arithmetic']+=1
            if not prime(P) or not prime(Q):continue
            c['prime']+=1
            C=[Q*(P-d*k)-3 for d in (7,10,13,16)]
            if any(any(y%p in (0,1) for y in C) for p in ps if p%3==2):continue
            c['split test']+=1
            if any(any(y%p==1 for y in C) for p in ps if not quart[p]):continue
            c['quartic']+=1
            examples.append((k,a))
print(c,examples[:5])
print('split but quartic fails',[p for p in ps if p%3==1 and not quart[p]])
