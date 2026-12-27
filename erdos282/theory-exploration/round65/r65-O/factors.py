# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Polynomial zero rows and persistence for several nonconstant prefixes."""
from math import gcd,isqrt
if not __debug__:raise RuntimeError
def prefix(a,b,K):
    word=[]
    for _ in range(K):
        if a<=1:return word
        d=(b//a+1)|1
        r=a*d-b;g=gcd(r,b*d)
        y=r//g
        assert 0<r<2*a and gcd(y,a)==1
        word.append((a,y,g))
        a,b=y,b*d//g
    return word
for a in (2,4,7,13):
    k=5
    words={tuple(w) for b in range(2*a+1,5000,2) if gcd(a,b)==1 and len(w:=prefix(a,b,k))==k}
    assert words
    sample=sorted(words)[:25]
    count=0
    for word in sample:
        for p in (101,103,107,109,113):
            if any((x*y*g)%p==0 for x,y,g in word):continue
            marks=[set() for _ in range(k+1)]
            for b in range(p):
                z=b
                if not b:marks[0].add(b)
                for i,(x,y,g) in enumerate(word,1):
                    if not (z+g*y)%p:marks[i].add(b)
                    z=z*(z+g*y)*pow(x*g,-1,p)%p
                assert sum(b in m for m in marks)==(z==0)
            count+=sum(map(len,marks))
    print(a,len(words),len(sample),count)
