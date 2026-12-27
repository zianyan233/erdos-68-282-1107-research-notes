# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Reject the attempted all-+1 forcing step. No positive integer is certified."""
from math import prod, gcd
if not __debug__: raise RuntimeError
def val(n,p):
 if n==0:return float('inf')
 j=0
 while n%p==0:n//=p;j+=1
 return j
def images(p,x,y,A,pad=1):
 q=val(x,p);J=1 if p==2 else 0
 def row(a,h,extra):
  m=p**h
  if a%p==0 and (x%p==0 or y%p==0 or J):return
  if (a+y)%p**min(h,q):return
  if h>=q+J and (J and not (a+y)%p**(q+1)):return
  W=val(2*a+y,p)
  if h<q+J or W>=h:
   if h>=q+J and extra<1:return
   for j in range(p):
    yield from row(a+j*m,h+1,extra-int(h>=q+J))
   return
  t=h+W-q
  if t<=0:
   for j in range(p):yield j,1
  else:
   d=p**t;b=a*(a+y)//p**q*pow(x//p**q,-1,d)%d
   yield b,t
 return {v for a,h in A for v in row(a,h,pad)}
def audit(p,H,pad=1):
 A={(i,1) for i in range(p)}
 for x,y in zip(H,H[1:]):
  A=images(p,x,y,A,pad)
 return A

H=list(range(2,18))+[26,51,100,61,64,83,128,53,26]
assert all(1<y<2*x and (y+x)%2 and gcd(x,y)==1 for x,y in zip(H,H[1:]))
P=[2,3,5,7,11,13,17,43,53,61,83]
d=prod(H)
for p in P:
 while d%p==0:d//=p
assert d==1
for p in P:
 A=audit(p,H,4 if p<10 else 1)
 goal={2:(15,5),3:(126,5),13:(9,1),43:(37,1)}.get(p,(0,1))
 assert goal in A
 print('prime',p,'post-prefix ball',goal)
for p in (13,43):
 def lap(j):
  b=9+13*j if p==13 else 37+43*j
  y=b*(b+43)*pow(26//gcd(p,26),-1,p*p)//gcd(p,26)
  return y*(y+78)*pow(129//gcd(129,p),-1,p*p)//gcd(129,p)%p
 # A simple first branch covers the entire target residue ball.
 roots=[j for j in range(p) if lap(j)==(9 if p==13 else 37)]
 assert roots
 print('simple lap roots',p,roots)
