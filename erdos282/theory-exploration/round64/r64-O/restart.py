# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Compare departures from +1 under an unrestricted or an inherited 2-state."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'round63/r63-redteam'))
from escape import seed,resets,options
if not __debug__:raise RuntimeError
def arrivals():
    yield 'free', (0,2,1,tuple(frozenset(range(1,m,2)) if p==2 else frozenset(range(m)) for p,m in zip(primes,[M[p] for p in primes])))
    main=seed(3)
    for a in range(4,194,3):
        if a in resets:
            temp=main
            for step in resets[a]:temp=next(u for u in options(temp) if u[1:3]==step)
            yield str(a),temp
        main=next(z for z in options(main) if z[1]==a+3)
from choices import primes,M
for kind,head in arrivals():
    print(kind,'mod 16',sorted({b%16 for b in head[3][0]}),'mod 9',sorted({b%9 for b in head[3][1]}))
    for x in range(2,72):
        opts=list(options(head))
        alts={s:(s[1:3],) for s in opts if s[1]!=x+1}
        for j in range(24):
            if not alts or len(alts)>350:break
            alts={v:h+(v[1:3],) for u,h in alts.items() for v in options(u)}
        if alts:
            print(kind,'inconclusive at',x,'states',len(alts),'sample',next(iter(alts.values()))[:6])
            break
        head=next((u for u in opts if u[1]==x+1),None)
        if not head:
            print(kind,'no extension',x)
            break
