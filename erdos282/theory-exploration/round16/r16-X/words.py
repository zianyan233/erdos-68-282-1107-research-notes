# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Finite consequences of the late moving-class conditions."""
if not __debug__:raise RuntimeError("assertions required")
def ext(w):
    for c in 'ABC':
        z=w+c
        if len(z)>=3 and len(set(z[-3:]))!=2:continue
        if len(z)>=14 and len(set(z[-14:]))<3:continue
        if w and c==w[-1] and w.count(c)>2:continue
        if len(w)>=2 and w[-1]==w[-2] and w.count(w[-1])==3 and w[w.index(w[-1])+1]!=c:continue
        yield z
W=['']
ns=[]
for i in range(1,20):
    W=[t for w in W for t in ext(w)]
    if i==18:
        assert 'ABBCCAABABABABABAB' in W
        print('abstract 18-letter survivor:',W[0])
    ns.append(len(W))
assert ns==[3,9,18,36,60,84,102,108,108,108,108,108,108,54,36,18,12,6,0]
print('PASS: prefix counts:',ns)
