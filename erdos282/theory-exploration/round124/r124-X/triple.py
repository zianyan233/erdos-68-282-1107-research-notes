# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from seek import *

def project(x, y):
    return unit(tuple((x[0]*v-xi*y[0])%p for xi,v in zip(x[1:],y[1:])))


def run3(d,L,scale):
    lam=scale**2
    U=annihilator(d,L,lam.numerator*pow(lam.denominator,-1,p)%p,4)
    table=[]
    for s,e,K in dicts(L):
        for a in range(2*L+1):
            r=e+a
            if r == 0: continue
            v=sig(L,K,a,U)
            if not v[0]:
                print("bad",v,d,L,scale,s,a,flush=True)
                continue
            table.append((r,a,s,v))
    table.sort()
    total=0
    for r,a,s,v in table:
        if d*r>3*L: break
        wset={}
        for R,A,S,V in table:
            if 2*R<3*r: continue
            if 3*R>2*d*r: break
            mid=9*R<=4*d*r
            end=4*R>=9*r
            if not mid and not end:continue
            k=project(v,V)
            total+=1
            if end:
                for u,b,t,w in wset.get(k,[]):
                    if 3*u>2*R or 2*max(a,A,b)%d:continue
                    print("triple",d,L,scale,r,a,s,u,b,t,R,A,S,flush=True)
            if mid:wset.setdefault(k,[]).append((R,A,S,V))
    return total

if __name__=="__main__":
    d,Lmax=map(int,sys.argv[1:3])
    scales=[F(x) for x in sys.argv[3:]]
    for L in range(d,Lmax+1,d):
        total=sum(run3(d,L,c) for c in scales)
        print("done3",d,L,total,flush=True)

