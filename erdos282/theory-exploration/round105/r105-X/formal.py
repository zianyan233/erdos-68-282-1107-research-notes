# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


"""Look for a rational input whose full infinite expansion specializes from
formal Laurent series at infinity. This checks *formal* obstructions only."""
from fractions import Fraction as F
from math import isqrt, gcd, lcm
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'round104'/'r104-X'))
from search import mul, sub, strip, add, scale, one

def sqrtq(x):
    if x<0:return None
    a,b=x.numerator,x.denominator
    n,d=isqrt(a),isqrt(b)
    if n*n==a and d*d==b:return F(n,d)

def sqrt_series(b,a,length):
    u=[sqrtq(F(b[0],a[0]))]
    if not u[0]:return None
    s=[u[0]*u[0]]
    c=2*a[0]*u[0]
    for i in range(1,length):
        t=sum(u[j]*u[i-j] for j in range(1,i))
        acc=(b[i] if i<len(b) else 0)-sum(a[j]*s[i-j] for j in range(1,min(i+1,len(a))))
        z=(acc-a[0]*t)/c
        s.append(2*u[0]*z+t)
        u.append(z)
    return u

def zpoly(d,c=1):return (F(c),)+(F(0),)*d

def value(a,x):
    p=0
    for y in a:p=p*x+y
    return p

def substep(a,b,x=0):
    diff=len(b)-len(a)
    if diff<2 or diff%2:return 'order',diff
    d=diff//2
    u=sqrt_series(b,a,d+1)
    if not u:return 'radical',F(b[0],a[0])
    c=value(u,x)
    adj=(-c)%1
    q=tuple(u[:-1])+(u[-1]+adj,)
    v=mul(q,q)
    h=sub(mul(a,v),b)
    if not h:return 'exact',d
    if h[0]<0:
        if adj: return 'sign',d
        adj=F(1)
        q=q[:-1]+(q[-1]+1,)
        v=mul(q,q)
        h=sub(mul(a,v),b)
    return 'ok',(q,h,mul(b,v),adj)

def seed(d,e=2,pow2=0):
    # H=t^d/(1+2/t^e)*2^pow2
    p=F(2)**pow2
    return mul(add(zpoly(e),(F(2),)),add(zpoly(e),(F(2),))),zpoly(2*d+2*e,p*p)

def trial(a,b,x=0,steps=7,loud=False):
    for j in range(steps):
        flag,out=substep(a,b,x)
        if flag!='ok':
            if loud:print(flag,out)
            return j,flag
        q,a,b,adj=out
        if loud:
            print(f"step={j}, degree={len(q)-1}, lead={q[0]}, adjust={adj}, constant={q[-1]}")
    return steps,'open'

if __name__=='__main__':
    for d in (2,6,10,14,18,22,26,30):
        print("d =",d)
        trial(*seed(d,2,-d//2),loud=True)

