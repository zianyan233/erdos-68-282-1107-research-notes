# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Keep a divergence flag through up to 41 steps, so merging histories never
erases a bad path. Allow an early reset only with its indicated three edges."""
from choices import *
for p in range(100,252):
    if all(p%d for d in range(2,isqrt(p)+1)):primes.append(p);M[p]=p
def seed(div):
    return (0,4,1,tuple(frozenset(range(0,M[p],div)) if p==3 else frozenset(range(1,M[p],2)) if p==2 else frozenset(range(M[p])) for p in primes))
resets={67:[(50,1),(13,1),(2,9)],193:[(98,3),(85,1),(2,81)]}
def check():
    main=seed(3)
    rows=[]
    for a in range(4,194,3):
        assert main[1]==a
        nxt=list(options(main))
        main,=[v for v in nxt if v[1]==a+3]
        word=resets.get(a,[])
        paths={(v,not word or v[1:3]!=word[0]) for v in nxt if v!=main}
        maxsize=len(paths)
        for i in range(1,41):
            if not paths:break
            paths={(v,flag or (i<len(word) and v[1:3]!=word[i])) for u,flag in paths for v in options(u)}
            maxsize=max(maxsize,len(paths))
        assert not any(flag for v,flag in paths),(a,i,len(paths))
        rows.append((a,i,maxsize,len(paths)))
    print('inputs',len(rows),'maximum set',max(r[2] for r in rows),'remaining',[(a,k) for a,_,_,k in rows if k])
if __name__=='__main__':check()
