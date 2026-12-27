# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
from fractions import Fraction as Q
from functools import lru_cache
from bins import patterns


@lru_cache(None)
def exact(base,N):
    # For x in [1,base), sweep bin changes for x * base**j.
    events=[]
    m=0
    p=1
    while p<4**N:
        f=(p.bit_length()-1)//2
        m|=1<<f
        while 4**(f+1)<p*base and f<N:
            events.append((Q(4**(f+1),p),f))
            f+=1
        p*=base
    yield_m=[m]
    for t,f in sorted(events):
        assert m>>f&1 and not m>>(f+1)&1
        m^=3<<f
        yield_m.append(m)
    return yield_m


def check(a,b,N):
    best=0
    for x in exact(a,N):
        for y in exact(b,N):
            z=~(x|y)
            h=(z&-z).bit_length()-1
            if h>=N:return N
            best=max(best,h)
    return best


if __name__=='__main__':
    P=patterns()
    result=sorted((check(a,b,28),a,b) for a,b in P)
    assert result[-1][0]<28
    assert 7**20>4**28
    assert 5**28>4**28 and 5**27>4**28
    print(len(P),'ratio pairs; (longest covered prefix, bases):',result)
