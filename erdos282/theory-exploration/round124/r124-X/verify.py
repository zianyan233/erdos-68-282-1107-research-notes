# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from seek import annihilator, sig, dicts


def check(d,L):
    C=d*d
    A=annihilator(d,L,C,4)
    offset=4*L
    M=L//d
    from seek import p
    for i in range(-(4*L//d),2*M):
        for U in A:
            assert (sum(min(j+1,2*d-1-j)*U[offset+i+j*M] for j in range(2*d-1)) - C*U[offset+i*d])%p==0


def halving(n):
    L=4*n
    K=next(K for s,e,K in dicts(L) if s==(L,))
    assert not any(sig(L,K,-n,annihilator(2,L,4)))


if __name__=='__main__':
    for d in range(2,8):
        for M in range(1,10):check(d,d*M)
    for n in (1,2,4):halving(n)
    print("annihilator: 54; known identity: 3")

