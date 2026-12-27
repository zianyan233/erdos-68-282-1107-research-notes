# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Reverse by exact rational subtraction; test a fourth step and nonvanishing."""
from math import gcd,isqrt
from fractions import Fraction as Q
from collections import Counter
import runpy
from pathlib import Path
if not __debug__:raise RuntimeError()
def walk(a,b):
    q=Q(a,b);H=[];D=[];G=[]
    for _ in range(4):
        if not q:break
        A,B=q.as_integer_ratio()
        D.append(1+2*((B+A-1)//(2*A)))
        q-=Q(1,D[-1])
        assert q>=0
        H.append(q.numerator)
        G.append(B*D[-1]//q.denominator)
    return H,D,G
def decoder(p,r,x,y):
    # construct by opposite orientation
    if gcd(p*r,3)*gcd(p,r)*gcd(p,y)!=1:return
    i=-pow(p,-1,r)%r
    while i*p%3!=1:i+=r
    j=(3*p*r-1-i*p)//r
    e=j-(1 if j*r<i*p else 2)*p
    f,h=divmod(e*y+x,p)
    assert h==0
    return f
C=Counter()
def test(a,x,y,z,V,f,F,u):
    s=2*x-3*y;d=y-z
    for M,B in [(0,1),(3,1),(5,2),(9,4),(81,4*u)]:
        E=s**3*(B*(a-f)-M*y)**2-24*d*B*B*f**4
        assert E%y==0
        if B%4 or y%2:assert E
        C['quarter exception']+=int(E==0)
    if F is None:return
    E2=9*u*u*d**3*(u*(s+3*d)-2*F)**2-4*(z-V)*F**4
    assert E2%z==0
    if y%2==0:assert E2%2
    C['fourth tested']+=1
for a in range(3,130):
    for b in range(6*a+3,27*a,6):
        if gcd(a,b)>1:continue
        H,D,G=walk(a,b)
        if G[:3]!=[1,3,1] or len(H)!=4 or H[2]<2:continue
        x,y,z,V=H;p,r,t,_=D;r//=3
        f=decoder(p,r,x,y)
        if f is None:continue
        C['three tested']+=1
        F=None
        if G[-1]==1 and t>1 and r>1:F=decoder(r,t,y,z)
        test(a,x,y,z,V,f,F,1)
lift=runpy.run_path(str(Path(__file__).resolve().parents[1]/'r36-O/lift.py'))['lift']
def prime(n):return all(n%i for i in range(2,isqrt(n)+1))
for i in range(10):
    P=10**(6+i//2)+100*i+1
    while not prime(P):P+=2
    K=(i+1)*130
    _,_,L,a,b,p,r,t,x,y,z=lift(P,K)
    H,D,G=walk(a,b)
    assert H[:3]==[x,y,z] and D[:3]==[p,3*r,5*t] and G[:3]==[1,3,1]
    assert gcd(P,a*x*y*z)==1 and b%P==0 and all(p*r*t%i for i in range(2,K+1))
    f=decoder(p,r,x,y);F=decoder(r,t,5*y,z)
    assert (f,F)==(1,30)
    test(a,x,y,z,G[3]*H[3],f,F,5)
    assert (64*(z-G[3]*H[3])-3)%z==0
    C['distinct L='+str(L)]+=1
    C['fourth g=1']+=int(G[-1]==1)
assert C['three tested']>100 and C['fourth tested']>30 and C['quarter exception']>=10
print(C)
