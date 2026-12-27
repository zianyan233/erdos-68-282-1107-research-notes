# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
from fractions import Fraction as F

def digits(v):
    out=[]
    while v:
        n=(v.denominator+v.numerator-1)//v.numerator
        n+=1-n%2
        out.append(n)
        v-=F(1,n)
        assert len(out)<64
    return out
def L(m):return F(2,m*(m-2))
def test(m,k):
    a=m; v=F(0)
    tails=[[],[]]
    for i in range(k):
        Q=a*(a-2);j=(Q+3)//2;M=Q*j//3
        assert M%6==3 and M*(M-2)>Q**3
        assert L(a)==F(1,j)+F(1,M)
        assert F(3,M*(M-2))<L(j)-F(1,M)==F(1,Q*(j-2))
        tails[i%2].append(j)
        tails[(i+1)%2].append(a-2)
        v+=L(a)
        u=v+F(1,m)
        assert digits(v)==tails[0]+([M] if i%2==0 else [])
        assert digits(u)==tails[1]+([M] if i%2 else [])
        w=F(1,M*(M-2))
        assert digits(v+w)==digits(v)+[w.denominator]
        assert digits(u+w)==digits(u)+[w.denominator]
        if m==693:assert digits(v+F(2,63))==[33]+digits(u)
        a=M
    print(m,k,'ok')
assert F(2,63)==F(1,33)+F(1,693)
assert F(3,693*691)<L(33)-F(1,693)
for m in (9,15,21,693):test(m,6)
