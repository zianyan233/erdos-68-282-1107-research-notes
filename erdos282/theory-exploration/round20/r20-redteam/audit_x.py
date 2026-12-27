# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent exact greedy runs, nonintegral trace divisors and small exit controls."""
from fractions import Fraction as F
from math import gcd,isqrt
if not __debug__:raise RuntimeError('assertions required')
def step(R):
    n=1+isqrt((R.denominator-1)//R.numerator)
    s=R-F(1,n*n)
    assert s>0 and R<F(1,(n-1)**2)
    return n,s
def run(h,n0,t=5):
    H=(1<<t)*h
    R=F(1,n0*n0-H*H)
    n=n0
    for j in range(t):
        actual,s=step(R)
        assert n==actual and F(n*n)-1/R==H*H
        m,_=step(s)
        assert H*m==n*n-H*H//2
        R,n,H=s,m,H//2
    assert H==h and R==F(1,n*n-h*h)
    _,s=step(R)
    m,r=step(s)
    y,u=step(r)
    if h==1:
        assert n%2==1 and m==n*n
        assert y==n**3-(n-1)//2
        assert r.numerator==1 and r.denominator==n**6-n**4
        D=n**3+(n-1)**2//4
        assert u.numerator==D//gcd(D,y**4)
        assert n*n<=u.numerator*16**4 and u.numerator<=3*n*n
        nxt,_=step(u)
        assert n**9<=4*nxt*nxt and nxt*nxt<=4*n**9
        return (1,u.numerator.bit_length(),nxt.bit_length())
    q=F(n*n,h).denominator
    assert 2*m*h!=2*n*n-h*h
    N=(m*m-1/s)*q*q
    assert N.denominator==1 and N>=m*q
    assert r.numerator==N//gcd(int(N),m**4)
    assert r.numerator*h**15>=m and y*y<=4*m**3*q
    assert r.numerator**98>=y**50
    return q
rates=[]
for t in (5,6,8):
    for M in range((1<<t)+1,(1<<t)+25):
        rates.append(run(1,M<<t,t))
for h in range(3,42,2):
    for offset in range(10):assert run(h,32*h*(100*h+offset))==1
for p in (3,5,7,11):
    h=p**32
    q=run(h,32*(h//p)*(p**36+1))
    assert q==h
print("PASS: 72 unit exits (first and last bit sizes)",rates[0],rates[-1])
print("PASS: 204 other exits, including four maximal denominator losses q=h")
tests=0
for q in range(1,24):
    for p in range(2*q+1,2*q+13):
        if gcd(p,q)!=1:continue
        f=[0,1]
        for i in range(2,65):
            f.append(p*f[-1]-q*q*f[-2])
            assert gcd(f[i],q)==1
        for k in range(1,33):
            for l in range(1,65):
                assert gcd(f[2*k],f[l])==f[gcd(2*k,l)]
                tests+=1
print("PASS: homogenized Lucas gcd tests",tests)
# Two-step collision: a pole does not have to survive in the reduced numerator.
assert step(F(1,198))==(15,F(1,1650))
print("PASS: negative control on pole routing")
# Blocks of 11 states, not 10: each internal 10-edge interval must have
# a break; in this control, no break with two ordinary endpoints is allowed.
allowed=[]
for width in (10,11,12,22,23,33,100):
    # DP by trailing number of ordinary states, minimising event count.
    dp={0:0}
    for i in range(width):
        nxt={0:min(dp.values())+1}
        for tail,cost in dp.items():
            if tail<10:nxt[tail+1]=cost
        dp=nxt
    assert min(dp.values())==width//11
    allowed.append(min(dp.values()))
print('PASS: 11-state charging; minimum exceptional counts under block rule',allowed)
