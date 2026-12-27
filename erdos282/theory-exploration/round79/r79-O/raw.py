# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from math import gcd
if not __debug__:raise RuntimeError
# Test lifting the signed identity through nontrivial second cancellation.
count={3:0,9:0}
for A in range(20,500):
    for d in (1,3,5,7,9):
        B=A-d
        if gcd(A,B)>1:continue
        for P in range(503,800,2):
            if gcd(P,3*B)>1:continue
            b=A*P-B
            if b%3:continue
            x=(b*P//B+1)|1
            if x%3:continue
            Q=x//3;U=B*x-b*P;g=gcd(U,b*P*x)
            if g not in count or gcd(P,U)>1:continue
            C=U//g
            if C<3:continue
            y=b*P*x//g
            z=(y//C+1)|1
            out=C*z-y
            f=3*B*pow(P,-1,U)%U
            j=U-B
            # g*B*out=B*(U*z-bP*x); B*x=bP+U
            assert (g*B*out+(b*P)**2)%U==0
            assert (g*out*f**4-9*j**3*(3*(d-j)-f)**2)%U==0
            delta=2*B-U
            assert (32*g*out*f**4+9*delta**3*(3*(delta+2*d)-2*f)**2)%U==0
            count[g]+=1
print('synthetic cancellation rows',count)
