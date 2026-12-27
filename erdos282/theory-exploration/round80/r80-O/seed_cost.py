# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Verify the local sets forward; recombine by an independent two-modulus search."""
from math import prod
from bisect import bisect_left
from lift_audit import W,P,certificate
from short_seed import all_local

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

S={
1:1263724980094059563084883348482487718884838993485,
2:28681752832150245641818825045638875278304053995840491500104023904642228388054584526037625,
3:4365444859255068367219667713617289829410802981521466555365368858599791812502269448257174734952696444357352731033753152982225194775}

def verify(p,L):
    m,V=all_local(p,L)
    X=W*L+(W[0],)
    assert m==p**sum(x%p==0 for x in X)
    size={684113:8**L,171029:16**L,684119:2*4**L,684121:3*2**L,342061:8**L//2}
    assert len(V)==size[p]
    for v in V:
        assert 0<v<m
        q=m
        for x,y in zip(X,X[1:]):
            if x%p==0:
                assert v%p and (v+y)%p==0
                q//=p
                if q==1:break
                v=v*((v+y)//p)*pow(x//p,-1,q)%q
            else:
                v=v*(v+y)*pow(x,-1,q)%q
        if p==684113:assert q==p and (v+3)%p==0
        else:assert q==1
    return m,V

def crt(M,a,N,b):
    z=pow(M,-1,N)
    # Return residues modulo M*N by first solving the congruence in b modulo N.
    return (x+M*((y-x)*z%N) for x in a for y in b)

def confirm(L):
    ms,vs=verify(171029,L)
    mr,vr=verify(342061,L)
    A=ms*mr
    mt,vt=verify(684113,L)
    mu,vu=verify(684119,L)
    mv,vv=verify(684121,L)
    B=30*mt*mu*mv
    inv=pow(B,-1,A)
    Z=sorted(a*inv%A for a in crt(ms,vs,mr,vr))
    small=crt(30,[15],mv,vv)
    small=crt(30*mv,small,mu,vu)
    best=A*B
    for c in crt(30*mv*mu,small,mt,vt):
        s=c*inv%A
        i=bisect_left(Z,s)
        z=(Z[i]-s) if i<len(Z) else Z[0]+A-s
        best=min(best,c+B*z)
    assert best==S[L]
    certificate(best,L)
    print(L,"laps, independently confirmed marked minimum",best)

if __name__=="__main__":
    for L in range(1,4):confirm(L)
