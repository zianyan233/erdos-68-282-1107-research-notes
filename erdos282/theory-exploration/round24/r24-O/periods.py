# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""All phases; finite fields; use divided differences even at multiple roots."""
from pathlib import Path
import runpy
from math import prod
if not __debug__:raise RuntimeError('assertions required')
words=runpy.run_path(str(Path(__file__).resolve().parents[2]/'round23/r23-O/slots.py'))['words']
assert len(words)==5
pairs=points=collisions=entries=0
for a in words:
    for p in range(3,101,2):
        if prod(a)%p==0 or any(p%i==0 for i in range(2,p)):continue
        inv=[pow(k,-1,p) for k in a]
        for phase in range(8):
            pairs+=1
            for z in range(p):
                t=z;der=1;period=0
                for step in range(8*12):
                    j=(phase+step)%8
                    der=der*(2*t+a[(j+1)%8])*inv[j]%p
                    t=t*(t+a[(j+1)%8])*inv[j]%p
                    if step%8==7 and t==z:
                        period=(step+1)//8
                        break
                if not period:continue
                points+=1
                for k in range(2,12//period+1):
                    # Orbit quotient via differences of F^r(X) and F^r(F(X)).
                    # Both arguments coincide at this fixed residue.
                    quotient=0;factor=1;u=v=z
                    for r in range(k):
                        quotient=(quotient+factor)%p
                        for step in range(8*period):
                            j=(phase+step)%8
                            b=a[(j+1)%8]
                            factor=factor*(u+v+b)*inv[j]%p
                            u,v=u*(u+b)*inv[j]%p,v*(v+b)*inv[j]%p
                    assert quotient==sum(pow(der,r,p) for r in range(k))%p
                    if quotient==0:
                        collisions+=1
                        assert (k%p==0 if der==1 else pow(der,k,p)==1)
                x=(-z-a[(phase+1)%8])%p
                if x==z:continue
                j=phase
                seen={}
                while (j,x) not in seen:
                    seen[j,x]=len(seen)
                    x=x*(x+a[(j+1)%8])*inv[j]%p
                    j=(j+1)%8
                assert seen[j,x]==1 and len(seen)==8*period+1
                entries+=1
assert min(pairs,points,collisions,entries)>0
d=256
for n in range(2,201):
    assert sum(n//m*d**(2*m) for m in range(1,n) if n%m==0)<=3*d**n
print('PASS phase-prime pairs, periodic residues, vanishing quotients, first entries',pairs,points,collisions,entries)
