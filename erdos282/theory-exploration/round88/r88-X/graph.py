# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


"""Enumerate all interior degree transitions, without assuming they are realizable."""
from string import ascii_uppercase


def core(rmax):
    V=[(r,h) for r in range(1,rmax+1) for h in range(2*r,4*r+1)]
    while True:
        E=[(u,v,d) for u in V for v in V for d in range(1,3*rmax+1)
           if 2*d*v[0]>=3*u[0] and d*v[1]<=u[1]+2*u[0]]
        U=[u for u in V if any(x==u for x,y,d in E) and any(y==u for x,y,d in E)]
        if U==V: return V,E
        V=U


if __name__=="__main__":
    V,E=core(3)
    assert V==[(1,2),(1,3),(2,4),(2,5),(3,6),(3,7),(3,8),(3,9)]
    a=dict(zip(V,ascii_uppercase))
    high="BDH"
    ans={}
    for u in V:
        out=[]
        for x,y,d in E:
            if x!=u: continue
            if a[y] in high:
                assert a[x] in high and d*y[1]==x[1]+2*x[0]
            elif a[x] in high: continue
            out.append(a[y]+str(d))
        ans[a[u]]=" ".join(out)
        print(a[u],u,"->",ans[a[u]])
    assert ans==dict(A="A2 C1",B="D1",C="A3 A4 C2 E1 F1 G1",D="B3 H1",
                     E="A5 A6 C3 E2",F="A5 A6 C3 E2",G="A5 A6 A7 C3 E2 F2",H="B5 D3")

