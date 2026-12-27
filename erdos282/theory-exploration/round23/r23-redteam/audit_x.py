# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Start with exact fractions and infer roots; spot-check odd, even and one."""
from fractions import Fraction as F
from math import isqrt,gcd,lcm
if not __debug__:raise RuntimeError('assertions required')
def same(x,y):
    z=x/y
    return isqrt(z.numerator)**2==z.numerator and isqrt(z.denominator)**2==z.denominator
def roots(N,h):
    z=F(1,N*N-h*h);out=[z];ns=[]
    for _ in range(4):
        n=1+isqrt((z.denominator-1)//z.numerator)
        z-=F(1,n*n)
        assert z>0
        out.append(z);ns.append(n)
    assert ns[0]==N and all(a<b for a,b in zip(ns,ns[1:]))
    assert all(x.numerator==1 for x in out[:3]) and same(out[0],out[1])
    d=gcd(out[1].denominator,ns[1]**2)
    k=lcm(out[1].denominator,ns[1]**2)//out[2].denominator
    assert d==k
    return ns,out,d
for N,h in [(1435,41),(36,8),(92,2)]:
    ns,R,d=roots(N,h)
    if h==41:assert d==225 and not same(R[2],R[3])
    if h==8:assert d==4 and R[3].numerator==4
    if h==2:assert d==1 and R[3].numerator==1 and R[4].numerator>1
    print('PASS: full payment',N,h,ns[:2],d,[x.numerator for x in R])
# The odd obstruction is not true at an isolated unit step with no prior gap constraint.
example=None
for g in range(3,101,2):
    a=(g*g-1)//2
    for f in range(1,a+1):
        if a*a%f:continue
        t,m2=divmod(a*a//f-f,2)
        if m2 or t<=0 or gcd(t,g)>1:continue
        m=g*t
        if not g**4<2*m-1:continue
        R=F(1,m*m-g**4)
        x=R-F(1,m*m)
        y=1+isqrt(x.denominator-1)
        if same(x,x-F(1,y*y)):
            example=g,m,y
            break
    if example:break
print('isolated-step search (not used as a proof)',example)
assert example==(11,9889,808141)
# Start with the claimed sharp families, generate all steps with the true ceiling,
# do not use the recurrence when producing the orbit.
count=0
for r in range(1,6):
    for q in range(2,22,2):
        qr=q**(2**r)//(2**(2**r-1))
        H=2**r*qr**2
        m=H*(q*H+1)//q
        R=F(1,m*m-H*H)
        for j in range(r+2):
            y=1+isqrt((R.denominator-1)//R.numerator)
            assert R.numerator==1 and y*y-R.denominator==(H//(2**j))**2
            d=gcd(R.denominator,y*y)
            nxt=R-F(1,y*y)
            k=lcm(R.denominator,y*y)//nxt.denominator
            if not j:
                assert k==q*q and k**(2**r)==2**(2*(2**r-1))*H//(2**r)
                if r==1:assert d//k==H//2
            if j==r:assert d==k
            R=nxt
        assert R.numerator==qr**4//4
        count+=1
print('PASS: sharp families at depths 1..5, actual reduced numerator after exit',count)
