# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Construct ordinary two-lap prefixes and check displacements from integers, no imported lifting algorithm."""
from pathlib import Path
from math import prod,gcd,lcm
import ast
if not __debug__:raise RuntimeError("assertions required")
archive=Path(__file__).resolve().parents[4]/"math-sprint-20261215/sync-erdos282-odd-greedy-notes/updates/2026-12-21/atg-witt-jets-and-carries/experiments/residues.py"
data=archive.read_text().splitlines()
def table(name):return ast.literal_eval(next(s.split('=',1)[1] for s in data if s.startswith(name+' =')))
def vp(x,p):
    assert x
    e=0
    while x%p==0:x//=p;e+=1
    return e
def admissible(x,w,p,h):
    for i in range(17):
        if h==0:return True
        a,c=w[i%8],w[(i+1)%8]
        e=vp(a,p)
        if x%p==0 or (x+c)%p**min(h,e):return False
        if h<=e:return True
        h-=e
        m=p**h
        x=x*((x+c)//p**e)*pow(a//p**e,-1,m)%m
    return True
def grow(w,p,h=0,x=0):
    if h==2*vp(prod(w),p)+1:return x,p**h
    for digit in range(p):
        y=x+p**h*digit
        if admissible(y,w,p,h+1):
            z=grow(w,p,h+1,y)
            if z:return z
def test(w,S):
    x=0;M=1
    for p in S:
        y,m=grow(w,p)
        x+=M*((y-x)*pow(M,-1,m)%m);M*=m
    x+=M
    z=-x-w[1]
    y=x;D=[]
    for j in range(16):
        a,c=w[j%8],w[(j+1)%8]
        assert gcd(a,y)==1 and y%2 and (y+c)%a==0 and (y+c)//a%2==1
        if not j:assert z*(z+c)==y*(y+c)
        y=y*((y+c)//a)
        if j%8==7:D.append(y-z)
    assert gcd(y,prod(w))==1
    U=D[:]
    for p in S:
        assert min(vp(d,p) for d in D)<=vp(D[0],p)+vp(prod(w),p)
        U=[d//p**vp(d,p) for d in U]
    assert U[1]%U[0]==0
    return x.bit_length(),(U[1]//U[0]).bit_length()
results=[]
for word,S in zip(table('WORDS'),table('PRIMES')):
    results.append(test(word,S))
print("PASS: two-lap prefixes, (start bits, quotient bits)",results)
# Test the gap estimate beyond two lags directly with the real polynomial
# on a small auxiliary integral orbit. This example is not an odd orbit.
for z in range(-19,-1):
    y=z;D=[]
    for _ in range(10):y=y*(y+1);D.append(y-z)
    for p in (2,3,5,7,11,13):
        for i in range(10):
            for j in range(i+1,10):
                assert min(vp(D[i],p),vp(D[j],p))<=vp(D[j-i-1],p)
print('PASS: 4860 distinct pair comparisons on auxiliary integral orbits')
