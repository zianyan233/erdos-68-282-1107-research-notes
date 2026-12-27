# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Bad-prime splitting, scaled secants and the length-ten reflection certificate."""
from itertools import product
if not __debug__:raise RuntimeError()
A=(8,11,16,13,16,11,8,13)
def block(p,j,x):
    # 4 rows ending in a single division by p. Record lift coefficient
    # p times the derivative at this regular branch.
    d=1;y=x
    for l in range(4):
        a=A[(j+l)%8];c=A[(j+l+1)%8]
        assert a%p!=0 or l==3
        if y%p==0:return None
        d=d*(2*y+c)*pow(a if l<3 else a//p,-1,p)%p
        if l==3:return d if (y+c)%p==0 else None
        y=y*(y+c)*pow(a,-1,p)%p
def branches(p,j):
    return {x:d for x in range(1,p) if (d:=block(p,j,x))!=None}
R={(p,j):branches(p,j) for p,j in [(13,0),(13,4),(11,2),(11,6)]}
print('branches (including singular)',R)
assert R[13,0]=={4:12,11:1} and R[13,4]=={6:2,9:11}
assert R[11,2]=={4:5,5:6}
assert R[11,6]=={1:10,3:3,6:8,8:1,10:0}
for t in range(11):
    y=10+11*t
    for j in (6,7,0):
        y=y*(y+A[(j+1)%8])*pow(A[j],-1,121)%121
    assert y*(y+16)//11%11==7
def pm(x,p):return {x%p,-x%p}
for j in (0,4):
    a,b=R[13,j]
    E=(2*a+11)%13
    assert (2*b+11)%13==13-E
    d=R[13,j][a]
    hits=[]
    for t in range(1,13):
        c,e=R[13,(j+4*t)%8]
        if E in pm((c-e)*pow(d,-1,13),13):hits.append(t)
        d=d*R[13,(j+4*t)%8][c]%13
    assert hits==([11,12] if j==0 else [1,12])
    print('possible collision half-laps',j,hits)

X=(2,4,-2,-4)
def menu(a,b,c,d):
 if a+b:return {(a+b)%11}
 e=10 if abs(a)==2 else 3
 if c==d:return set(range(1,11))
 return {s*pow(e,-1,11)%11 for s in (1,-1)}|{s*(c-d)*pow(5*e,-1,11)%11 for s in (1,-1)}
def ok(w):
 for t in range(1,(len(w)-2)//2+1):
    a,c=len(w)-2-t,len(w)-2
    if not menu(w[a],w[c],w[a+1],w[c+1]) & menu(w[a],w[a-t],w[a+1],w[a-t+1]):return False
 return True

for a in X:assert R[11,6][(a-1)%11]==(10 if abs(a)==2 else 3)*(1 if a>0 else -1)%11
states=[()]
for n in range(10):
    states=[w+(x,) for w in states for x in X if ok(w+(x,))]
assert len(states)==140
patterns={tuple(abs(x) for x in w[:-1]) for w in states}
assert len(patterns)==4 and all(w[2:]==w[:-2] for w in patterns)
print('PASS windows',len(states),'unsigned prefixes',sorted(patterns))
