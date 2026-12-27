# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from fractions import Fraction as F
from math import isqrt
def poly(x): return list(map(F,x))
def mul(*args):
    p=[F(1)]
    for q in args:
        r=[F(0)]*(len(p)+len(q)-1)
        for i,a in enumerate(p):
            for j,b in enumerate(q):r[i+j]+=a*b
        p=r
    return p
def sub(a,b):
    c=[(a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
    while c and c[-1]==0:c.pop()
    return c
def root(B,A):
    d=(len(B)-len(A))//2
    c=F(B[-1],A[-1]); h=F(isqrt(c.numerator),isqrt(c.denominator))
    if h*h!=c or (len(B)-len(A))%2:return
    n=[F(0)]*d+[h]
    for k in range(d-1,-1,-1):
        D=sub(B,mul(A,n,n))
        coeff=(D[d+k+len(A)-1] if len(D)>d+k+len(A)-1 else 0)/(2*h*A[-1])
        n[k]=coeff
    return n
def test(t):
    B=mul(t,t,sub(mul(t,t),[1]));A=poly([1])
    for i in range(6):
        n=root(B,A)
        if not n:
            print('not polynomial',len(B)-len(A),B[-1]/A[-1])
            break
        if i in (0,1):n[0]+=F(1,2)
        print('poly',' '.join(str(s) for s in n))
        A,B=sub(mul(A,n,n),B),mul(B,n,n)
        if A[-1]<0:print('wrong sign!');break
if __name__=='__main__':test(poly([1,0,1]))
