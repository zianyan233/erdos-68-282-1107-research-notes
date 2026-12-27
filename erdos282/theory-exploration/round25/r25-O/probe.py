# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Finite-field lag-p test; local rows, not infinite orbits."""
from pathlib import Path
from math import prod
import runpy
words=runpy.run_path(str(Path(__file__).resolve().parents[2]/'round23/r23-O/slots.py'))['words']
counts=[0]*5
examples=[];mixed=[];total=0
for a in words:
    for p in range(5,4000,2):
        if any(p%i==0 for i in range(2,p)) or pow(-1,(p-1)//2,p)!=1:continue
        S={2}|{q for q in range(3,max(a)+1) if prod(a)%q==0 and all(q%i for i in range(2,q))}
        if any(pow(q,(p-1)//2,p)!=1 for q in S):continue
        for j in range(8):
            def step(x):
                for k in range(j,j+8):
                    x=x*(x+a[(k+1)%8])*pow(a[k%8],-1,p)%p
                return x
            P=[step(x) for x in range(p)]
            deg=[0]*p
            for t in P:deg[t]+=1
            todo=[x for x,d in enumerate(deg) if not d]
            for t in todo:
                deg[P[t]]-=1
                if not deg[P[t]]:todo.append(P[t])
            cyc={x for x,d in enumerate(deg) if d}
            T=P[:];Y=list(range(p));k=p
            while k:
                if k%2:Y=[T[t] for t in Y]
                T=[T[t] for t in T];k//=2
            signs={}
            for b in sorted(cyc):
                z=(-b-a[(j+1)%8])%p
                counts[0]+=1
                if P[z]==z:continue
                counts[1]+=1
                y=Y[z]
                u=(y-z)*pow(P[z]-z,-1,p)%p
                if not u:continue
                counts[2]+=1
                signs[b]=pow(u,(p-1)//2,p)
                if signs[b]==1:continue
                counts[3]+=1
                if b!=z:counts[4]+=1
                if len(examples)<5:examples.append((a,p,j,b,z,u))

            while cyc:
                t=min(cyc);o=[]
                while t in cyc:
                    o.append(t);cyc.remove(t);t=P[t]
                total+=1
                if {signs.get(k) for k in o}>={1,p-1}:mixed.append((a,p,j,o,[signs.get(k) for k in o]))
print('cycles, mixed signs',total,len(mixed))
print('shortest mixed',min(mixed,key=lambda a:len(a[3])))
print('cycles, regular, nonzero, nonsquare, locally distinct',counts,examples)
