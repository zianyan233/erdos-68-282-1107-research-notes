# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent residue enumeration: quotient the 2197 test by all twelfth roots."""
from itertools import product
from collections import Counter
if not __debug__:
    raise RuntimeError('assertions required')
M=13**6
def address(v):
    # In the unrolled eight-row cycle only 13 is not invertible.
    ans=[]
    mod=M
    for j in range(6):
        if v%13 not in ((6,9) if j%2==0 else (4,11)):
            return None
        ans.append(v%13)
        heads=(16,11,8,13,8) if j%2==0 else (8,11,16,13,16)
        for i,a in enumerate(heads[:-1]):
            v=v*(v+heads[i+1])%mod
            if a==13:
                assert v%13==0
                v//=13
                mod//=13
            else:
                v=v*pow(a,-1,mod)%mod
    return tuple(ans)

def unit_tag(x,y):
    a=11*(x+y+11)
    depth=6
    while a%13==0 and depth:
        a//=13
        depth-=1
    mod=13**min(depth,3)
    if mod==1:
        return 1,0
    return mod,pow(a*pow(x+11,-2,mod),12,mod)

def main():
    states={}
    for v in (13*h+r for h in range(M//13) for r in (6,9)):
        key=address(v)
        if key:
            assert key not in states
            states[key]=v
    assert len(states)==64
    edge={(x,y):unit_tag(x,y) for u,x in states.items() for v,y in states.items()
          if u[2:]==v[:4]}
    assert len(edge)==256
    image={pow(i,12,2197) for i in range(1,2197) if i%13}
    assert image==set(range(1,2197,13))
    # Independent approach: explicitly enumerate all allowed common labels.
    pairs=set()
    for d in image:
        allowed=[e for e,(m,r) in edge.items() if d%m==r]
        for (x,y),(a,b) in product(allowed,repeat=2):
            pairs.add((x,a,y,b))
    counts=[]
    while True:
        counts.append(len(pairs))
        heads={e[2:] for e in pairs}
        tails={e[:2] for e in pairs}
        if len(counts)==4:
            assert all(x==a for x,a,y,b in pairs)
        nxt={e for e in pairs if e[:2] in heads and e[2:] in tails}
        if nxt==pairs:
            break
        pairs=nxt
    assert counts==[5960,602,348,304,256]
    assert pairs=={(x,x,y,y) for x,y in edge}
    print("unit image:",len(image),"vertices:",len(states),"edges:",len(edge))
    print("paired edges:",counts,"all source vertices diagonal by round 3")
    print("PASS: 7 equal projected labels force identical central six-symbol state.")
if __name__=='__main__':
    main()
