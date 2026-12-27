# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
from itertools import product
from fractions import Fraction
from math import gcd,prod
from subprocess import run
from sys import argv

def primes(n):
    p=3
    while n%2==0:n//=2
    while n>1:
        q=1
        while n%p==0:n//=p;q*=p
        if q>1:yield p,q
        p+=2

def actual(h,f,i,p,q):
    ans=[]
    for s in ((i+1)%4,(i+2)%4):
        b=-Fraction(f[s]*h[(s+1)%4],2)
        for u in range(3):
            j=(s+u)%4
            if j==i:break
            b=b*(b+f[j]*h[(j+1)%4])/(h[j]*f[j])
        if (b.numerator+b.denominator*f[i]*h[(i+1)%4])%q==0:ans.append(s)
    return ans

def formal(h,f,i,q):
    x=[h[(i+k)%4]*prod(f[(i+j)%4] for j in range(k)) for k in range(4)]
    _,a,b,c=x;g=prod(f)
    H=[b*b*(b*b-4*a*c)**2+256*g*a**5*c,c**3+16*g*a*b*b]
    return [(i+1+j)%4 for j,v in enumerate(H) if v%q==0]

def necessary(h,f):
    for i in range(4):
        for p,q in primes(h[i]):
            a=actual(h,f,i,p,q)
            assert a==formal(h,f,i,q)
            if not a:return False
    return True

def brute(N):
    out=[]
    fees=[(1,1,1,g) for g in (3,5,7,9,11,13,15)]
    fees.extend(tuple((3 if i==j else 1) for i in range(3))+(g,) for j in range(3) for g in (3,5))
    for f in fees:
        G=prod(f)
        def rec(h):
            k=len(h)
            if k==4:
                if 2*h[-1]<=f[-1]*h[0]:return
                for i,a in enumerate(h):
                    if a%2:continue
                    if h[i-2]%4==a%4==0:return
                    if (h[i-1]*h[(i+1)%4]*f[i-1]*f[i]+1)%gcd(2*a,8):return
                if necessary(h,f):out.append(h+f)
            else:
                bound=min(N+1,(2*h[-1]-1)//f[k-1]+1) if k else N+1
                for x in range(2,bound):
                    if k and (x-h[-1])%2==0:continue
                    if gcd(x,G)>1 or any(gcd(x,v) not in (1,2) for v in h):continue
                    rec(h+(x,))
        rec(())
    return sorted(out)

def critical(h,f,p):
    P=p**3
    for s in range(4):
        if not (h[s]*h[(s+1)%4])%p:continue
        b=-f[s]*h[(s+1)%4]*pow(2,-1,P)%P
        M=P;path=[]
        for u in range(8):
            j=(s+u)%4
            path.append((j,b%p))
            c=b*(b+f[j]*h[(j+1)%4]);d=h[j]*f[j]
            if d%p==0:
                if c%p:break
                c//=p;d//=p;M//=p
            b=c*pow(d,-1,M)%M
        else:raise AssertionError('unrejected center')
        print(p,s,path)

def check(n):
    q=run(['./find',str(n)],capture_output=True,text=True,check=True)
    print(n,q.stderr.strip())
    return sorted(tuple(map(int,s.split())) for s in q.stdout.splitlines())

if __name__=='__main__':
    assert check(48)==brute(48)
    h=(269,512,931,866);f=(1,1,1,5)
    assert necessary(h,f)
    if '--full' in argv:assert check(1100)==[h+f]
    for p in [269,19,433]:critical(h,f,p)
