# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Small-gap reachability avoiding the three isolated switch patterns.
Keep lanes and the doubled mod-eight condition, not the denominator."""
from collections import deque
from math import gcd
if not __debug__:raise RuntimeError
def word(d,T):
    l=d%3
    queue=deque([(l,(3,))]);seen=set()
    while queue:
        i,path=queue.popleft()
        if i==d-l+3:return path
        if (i,path[-3:]) in seen:continue
        seen.add((i,path[-3:]))
        for j in ([d-l+3] if i==d-l else [])+list(range(i+3,0,-2)):
            if j>=d and (i!=d-l or j!=i+3):continue
            if (d+j)%3==0 or (j-i-path[-1])%gcd(2*(T+i),8):continue
            w=path+(j-i,)
            if w[-3:]==(3,1,3):continue
            if len(w)>=4 and w[-4]==3 and w[-3]<0 and w[-3]%3 and w[-2]==3 and w[-1]>0:continue
            queue.append((j,w))
for d in range(4,27):
    if d%3:print(d,[word(d,T) for T in range(4)])
