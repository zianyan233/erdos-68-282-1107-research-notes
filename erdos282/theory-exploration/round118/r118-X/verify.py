# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from fractions import Fraction as F
count=0
for a in range(2,10):
    for b in range(2,10):
        v=[a,b]
        for j in range(12):
            v.append((v[-2]+1)*v[-1]-1)
        assert all(v[j+4]%v[j]==0 for j in range(1,len(v)-4))
        for i in range(7,12):
            p,x,y,z,w,u=v[i-5:i+1]
            M=x*y*z*w
            assert all(M%v[j]==0 for j in range(1,i))
            Q=F(M,u)
            assert 0<Q-(x*y-F(x,x+1))<F(2,w)
            I=(x*y-1)**2+2*y-2*p-2
            C=sum(F(M,v[j])**2 for j in range(i,len(v)))
            assert F(p+1,x+1)<C-I<3*F(p+1,x+1)
            count+=1
print('finite consistency cases:',count)

