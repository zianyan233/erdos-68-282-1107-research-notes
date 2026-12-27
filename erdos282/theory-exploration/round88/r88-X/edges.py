# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


import sys
from pathlib import Path
from math import comb
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"round86"/"r86-X"))
from eliminate import setup,Poly


def asym():
    d,g,bad=setup("asym")
    bad=bad*d[2]*g[14]
    # Symmetry about -g13/(14g14) is necessary if both factor through a quadratic.
    U=-g[13]
    V=14*g[14]
    G=(V*d[1]+2*U*d[2]).pp().strip(bad)
    print("asym d1",G)
    for k in (11,9,7,5,3,1):
        h=sum((comb(j,k)*g[j]*U**(j-k)*V**(14-j) for j in range(k,15)), Poly())
        G=G.gcd(h).strip(bad)
        print("asym",k,G)
        if G.d==0: break
    assert k==11 and G.c==[1]

    # If G/D is instead an even polynomial in a translated variable, first D|G.
    rem=g[:]
    quot=[Poly()]*13
    for i in range(12,-1,-1):
        c=rem[i+2]
        rem=[x*d[2] for x in rem]
        quot=[x*d[2] for x in quot]
        quot[i]=c
        for j in range(3): rem[i+j]-=c*d[j]
        assert not rem[i+2]
        if i==9: top=quot[:]
    R=rem[0].gcd(rem[1]).strip(bad)
    U=-top[11]
    V=12*top[12]
    h=sum((comb(j,9)*top[j]*U**(j-9)*V**(12-j) for j in range(9,13)),Poly())
    G=R.gcd(h).strip(bad)
    print("asym polynomial degree",R.d,"after z^9",G)
    assert G.c==[1]


def sym(branch):
    d,g,bad=setup(branch)
    assert all(not g[j] for j in range(1,15,2)) and not d[1]
    g=g[::2]
    bad=bad*d[2]*g[7]
    h=[Poly(1)]
    for j in range(1,6):
        h.append(g[7-j]*d[2]**j*g[7]**(j-1)-d[0]*g[7]*h[-1])
    A=h[1]
    B=4*h[2]-A*A
    C=8*h[3]-A*B
    F=64*h[4]-4*A*C-B*B
    G=64*h[5]-B*C
    R=F.gcd(G).strip(bad)
    print(branch,"E4,E5",F.d,G.d,"gcd",R,"raw",R.c)
    assert R.c==([1,-4,6,-4,1] if branch=="sym" else [1])


if __name__=="__main__":
    asym()
    sym("sym")
    sym("vertical")

