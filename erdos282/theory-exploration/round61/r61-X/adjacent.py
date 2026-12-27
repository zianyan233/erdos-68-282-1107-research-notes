# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Exact fourth-order test on actual starts including nonterminal thirds."""
from math import gcd,isqrt
from collections import Counter
if not __debug__:raise RuntimeError
seen=Counter();examples=[]
def check(t,w,n,m):
    f=t*n-w*m;z=f*m-w*n*n
    if n<5 or m<=n or z<=0 or t*(n-1)**2>=w*n*m or f*(m-1)**2>=w*n*n*m:return
    N=isqrt((w*(n*m)**2-1)//z)+1
    v=w*n*n//gcd(w*n*n,N*f)
    x=t*f-w*w*n
    y=t*x-w*w*f
    H=gcd(f,n*n)
    assert x>0 and y>0 and x*x%H==0 and w*z%H==0
    diff=(t*t-2*w*w)*n**4-w*z*N*N
    assert (diff*(v*v*H))%n**4==0
    b=v*f*N//(w*n*n)
    fp=b*m-v*N
    xp=b*fp-v*v*m
    yp=b*xp-v*v*fp
    assert (w**3*xp-v*v*y)*n**4==-v*v*f*diff
    seen['pairs']+=1
    if diff==0:
        assert yp*w**4*n*n==v**3*N*x*x
        seen['resonant']+=1
        if len(examples)<6:examples.append((t,w,n,m,N,v))
    if v<=w:seen['nonincrease']+=1
    if w==1:seen['unit']+=1
for q in range(17,3100):
    for a in range(1,(q+15)//16):
        if gcd(a,q)>1:continue
        n=isqrt((q-1)//a)+1
        if a*n*n==q:continue
        m=isqrt((q*n*n-1)//(a*n*n-q))+1
        h=gcd(n*m,q)
        check(a*n*m//h,q//h,n,m)
for t in range(3,5001):
    for j in (1,2):
        for g in (1,2):
            n=t*(t*j-g)-j
            check(t,1,n,t*n-(t*j-g))
print(seen,examples)
