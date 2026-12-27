# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from math import isqrt
from sys import argv

def ds(x):
    d=2; z=[1]
    while d*d<=x:
        if x%d==0:
            k=0
            while x%d==0: k+=1; x//=d
            z=[u*d**j for u in z for j in range(2*k+1)]
        d+=1
    if x>1:z=[u*v for u in z for v in (1,x,x*x)]
    return z

def step(n,r):
    if n*n%r: return None
    m=n*n//r-r//2
    R=(m+(r*r-1)//4) if r%2 else (r//2)**2
    t=isqrt(R)
    if t*t!=R or m*m%t: return None
    return m,t

def walk(n,r):
    path=[]
    while len(path)<12:
        if r%2: path.append((n,r))
        w=step(n,r)
        if not w:return path
        n,r=w
    return path

def seek(tmax):
    sq=[k*k%221 for k in range(221)]
    good=set(sq)
    cnt={}
    f=ds(1)
    for t in range(1,tmax):
        r=2*t+1
        e,f=f,ds(t+1)
        req=isqrt(r**3)//2
        for a in e:
            for b in f:
                R=a*b
                if R<req:continue
                N=r*(R*R-t*t)
                if N%221 not in good:continue
                n=isqrt(N)
                if n*n!=N or r*r>=2*n-1:continue
                path=walk(n,r)
                cnt[len(path)]=cnt.get(len(path),0)+1
                if len(path)>1:print(path,flush=True)
    print("seeds",cnt)
if __name__=='__main__': seek(int(argv[1]))

