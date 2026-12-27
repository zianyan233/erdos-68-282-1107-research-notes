# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
from itertools import product,combinations,combinations_with_replacement


def profiles(S):
    for choices in product((1,-1),repeat=3):
        T={}
        for (i,j),v in zip(combinations(range(3),2),choices):
            T[i,j]=v
            T[j,i]=v*(-1 if S[i]%4==S[j]%4==3 else 1)
        B=False
        A=[]
        for i in range(3):
            j,k=(t for t in range(3) if t!=i)
            P={1,S[j],S[k],S[j]*S[k]%8}
            E=''
            if 3 in P:
                for e in (0,1):
                    if all(T[i,a]**e==(1 if S[a] in (1,3) else -1) for a in (j,k)):
                        E+=str(e)
                if E and 5 in P:B=True
            A.append(E)
        if B:yield tuple(A)


if __name__=='__main__':
    for S in combinations_with_replacement((1,3,5,7),3):
        V=set(profiles(S))
        if V:print(S,sorted(V))
