# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent forward proof certificates; no imports from the lifting programs."""
from math import gcd,prod,isqrt

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

W=(684113,684116,684119,684122,684121,684122,684119,684116)
P={684113:(1,8),171029:(2,8,2),684119:(4,2,2),684121:(6,2),342061:(2,2,4)}
B={
1:9458809944487444042883900811538669216655456060753895,
2:7325564723363077458318027773825226031608631005227580273299030016312154523069127969646105237902315,
10:1059128252411297913764013659691116566925171152749953926873464888790524635393786688177052489167579805781942926500994249862354579557710301295020507930201879182576859153067275724088676386772849060054375070849665885242630983603092667949689271820571904909095038774523651145530678723915764747901881968322954478498908904134415701834624490860458088974212897936784641844876504503395426683682201311970497155859461980732042214630292545578144822047056621936083808341695}

def full(p):
    assert all(p%i for i in range(2,isqrt(p)+1))
    V=W*3
    I=[j for j in range(8) if V[j]%p==0]
    J=[-1]+I+[8+I[0]]
    counts=[]
    for a,b in zip(J,J[1:]):
        steps=[(pow(V[t],-1,p),V[t+1]%p) for t in range(a+1,b)]
        hits=bad=0
        for r in range(p):
            v=r
            simple=True
            for u,y in steps:
                if (2*v+y)%p==0:simple=False
                v=v*(v+y)*u%p
            if not (v+V[b+1])%p:
                assert simple and r
                hits+=1
            if not v:bad+=1
        if a==0:assert p==684113 and bad==18
        counts.append(hits)
    assert tuple(counts)==P[p]
    return counts

def certificate(b,L):
    # Shrink the exact modulus by each input head. Also check every reduction.
    X=W*L+(W[0],)
    M=30*prod(X[:-1])*prod(set(W))
    assert b>3*max(W) and b%30==15
    for x,y in zip(X,X[1:]):
        assert not M%x and gcd(b,x)==1 and 0<y<2*x and (b+y)%x==0
        d=(b+y)//x
        assert d%2==1
        M//=x
        b=b*d%M
        assert gcd(b,y)==1 and b%30==15
    assert (b+3)%W[0]==0

def ordinary(b):
    a=W[0]
    for y in W[1:]+(W[0],):
        d=b//a+1
        if d%2==0:d+=1
        a,b=a*d-b,b*d
        assert gcd(a,b)==1 and a==y and b%30==15
    return b.bit_length()

if __name__=='__main__':
    for x in W:assert any(x in (p,2*p,4*p) for p in P)
    for l,b in B.items():
        certificate(b,l)
        print(l,"laps",len(str(b)),"seed digits; all",8*l,"steps verified")
    print("ordinary one-lap endpoint denominator bits",ordinary(B[1]))
    for p in P:print("all residues",p,full(p))
