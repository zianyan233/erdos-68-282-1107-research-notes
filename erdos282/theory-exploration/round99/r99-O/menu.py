# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
from fractions import Fraction as F
from math import isqrt
from itertools import product
from collections import Counter

def roots(r):
    if r<0:return []
    s=F(isqrt(r.numerator),isqrt(r.denominator))
    if s*s==r:return [s,-s]
    return []
def nextsolutions(alpha,B,g,h,E,t,v,A,k,n,J,m):
    # A=0 means next R is nonpure
    if not A:zpool=roots(3*alpha)
    else:
        zpool=[]
        for M in roots(alpha*k*k*n*m*A*J):
            zpool += [(r-k*A)/2 for r in roots((k*A)**2+4*M)]
    for z in zpool:
        for w in roots((v*alpha)**2-4*z*alpha*v*E):
            K=(w-v*alpha)/(2*E)
            gamma=(K+F(g*B,4))/(2*t*E)
            if gamma>0:yield gamma

def tr(a,b,mode):
    return [(U,g,h) for U,g,h in product((1,2,4),(1,3),(1,3))
            if g*h%8==mode and g*U<2*a and h*b<2*U]
def windows():
    c=[F(1),F(2),F(4)]
    for U,f in product([1,2,4],[1,3]):
        c+= [F(U*f,2),F(2*U,f)]
    c=sorted({z for z in c if 1<=z<=4})
    for (a,b),(d,e) in product(list(zip(c,c[1:])),repeat=2):
        if a>=2 or a>=e:continue
        lo=max(F(1),d/b);hi=e/a
        if lo>=hi:continue
        for mode in [1,3]:
            if mode==3 and lo>=F(4,3):continue
            for sign in [-1,1]:
                x,z=((a+b)/2,(d+e)/2) if sign==1 else ((d+e)/2,(a+b)/2)
                low=lo if sign>0 else 1/hi
                high=hi if sign>0 else 1/lo
                detour=sign==1 and (lo<F(4,3) or hi>3)
                xin=tr(z,x,mode)
                xout=tr(x,z,mode)
                if xin and xout:
                    yield (sign,mode,low,high,xin,xout,detour,(a,b,d,e))
def enumerate_data():
    for sign,mode,low,high,xin,xout,detour,window in windows():
        for (B,g,h),(E,t,v) in product(xin,xout):
            alpha=F(g*g*B**3,16*h*t*E)
            for (A,k,n),(J,m,_) in list(product(xin,xout))+([((0,0,0),(0,0,0))] if detour else []):
                for gamma in nextsolutions(alpha,B,g,h,E,t,v,A,k,n,J,m):
                    yield sign,mode,B,g,h,E,t,v,A,k,n,J,m,gamma,low,high,window

expected={
   (-1,1,2,1,1,1,1,1,2,1,1,1,1,F(1,2)),
   ( 1,1,2,1,1,1,1,1,2,1,1,1,1,F(1,2)),
   ( 1,1,4,1,1,2,1,1,1,1,1,2,1,F(1,2)),
   ( 1,1,4,1,1,2,1,1,4,1,1,2,1,F(1,2)),
}
if __name__=='__main__':
    rows=list(enumerate_data())
    uniq={r[:-3] for r in rows}
    assert uniq==expected
    print('interval pairs including orientations/class',len(list(windows())))
    print('positive root tuples',len(rows),'distinct',len(uniq))
    for t in sorted(uniq):print(t)
    assert {r[:-3] for r in rows if 2*r[-4]>r[-3]}=={min(expected)}

