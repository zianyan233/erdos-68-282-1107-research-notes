# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Search only. The proof and final finite witnesses use no real approximations."""
from math import log2
from bisect import bisect_left
from functools import lru_cache
V5=(1,2,3,4,4,3,2,1)
V11=(1,-1,-1,1)*2


def search(N,L):
    @lru_cache(None)
    def pts(phase):
        i=phase//2
        if phase%2:x,y=2,7
        else:x,y=3,(5,11)[i%2]
        R=[]
        for a in range(1,int(N/log2(x))+1):
            if x==2:
                if a<3 or a%2!=i%2:continue
                B=[b for b in range(1,21) if b%2==i//2%2 and
                   pow(2,a,5)*pow(7,b,5)%5==V5[i] and
                   (pow(2,a,11)*pow(7,b,11)-V11[i])%11==0]
                step=20
            elif a%2:continue
            elif y==5:
                B=[b for b in range(1,11,2) if pow(3,a,11)*pow(5,b,11)%11==9]
                step=10
            else:B=[1];step=2
            for b in B:
                while (z:=a*log2(x)+b*log2(y))<N:
                    R.append((z,(x,a,y,b)))
                    b+=step
        return sorted(R)
    best=0
    path=None
    for phase in range(L+1):
        state=[]
        for z,x in pts(phase):
            if phase==0:state.append((z,1.,[x]));continue
            l=bisect_left(prev,(z-1,))
            r=bisect_left(prev,(z-.35,))
            if l<r:
                v,P=max((min(z-h,m),p)for h,m,p in prev[l:r])
                state.append((z,v,P+[x]))
        prev=state
        if not state:return None
    m,P=max((m,p) for _,m,p in prev)
    return 2**m,P


if __name__=='__main__':
    for N in (200,400,650,900,1200):
        for L in (8,16):
            print(N,L,search(N,L))
