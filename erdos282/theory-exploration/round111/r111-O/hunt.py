# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
import sys
from collections import Counter
from math import prod
def pp(H):
 n=prod(H)
 while not n%2:n//=2
 p=3
 while n>1:
  if not n%p:
   e=0
   while not n%p:n//=p;e+=1
   yield p,e
  p+=2
def survive(H,p,e,laps):
 m=p**(e*laps+1)
 for j,x in enumerate(H):
  if x%p==0 or H[(j+1)%len(H)]%p==0:continue
  A=H[j:]+H[:j]
  b=-A[1]*pow(2,-1,m)%m;M=m
  for y,z in zip(A*laps,(A[1:]+A[:1])*laps):
   if not b%p:break
   t=b*(b+z)
   while not y%p:
    if t%p:break
    t//=p;M//=p;y//=p
   if y%p==0:break
   b=t*pow(y,-1,M)%M
  else:
   if b%p:return True
 return False
def H(x):
 a,b,c,d,e=x
 return a,b,c,d,e,d,c,b
if __name__=='__main__':
 S=Counter()
 T=set()
 for line in sys.stdin:
  x=tuple(map(int,line.split()))
  if x in T:continue
  T.add(x)
  A=H(x)
  P=list(pp(A))
  fail=[p for p,e in P if not survive(A,p,e,3)]
  S[len(fail),len(P)]+=1
  if not fail:print('PROBE',x,flush=True)
  elif len(fail)==1:print('one missing',x,fail)
 print(len(T),S)
