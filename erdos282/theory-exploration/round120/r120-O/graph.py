# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
from math import gcd
from itertools import product
def split(a,A,n,B,W,p):
 Y=A*n-B;k=len(p)
 assert Y>0
 for t in range(k):
  P=[(x-p[t])%A for x in p];J=[j for j in range(k) if j!=t and P[j]==0]
  for Z in product((0,A),repeat=len(J)):
   for j,v in zip(J,Z):P[j]=v
   H=[sum(w*(P[i]-P[j]) for j,w in enumerate(W[i])) for i in range(k)]
   assert all(d%A==0 for d in H)
   C=[d//A for d in H];C[t]=0
   if any(c<0 or c>W[t][i] for i,c in enumerate(C)):continue
   w=a*Y-sum((A-P[i])*c for i,c in enumerate(C));assert w%A==0
   if w<0:continue
   C[t]=w//A
   # vertices: t remains, new vertex k gains C[i]
   R=[row[:]+[C[i]] for i,row in enumerate(W)]+[C+[0]]
   for i in range(k):
    if i!=t:
     R[t][i]-=C[i];R[i][t]-=C[i]
   Q=[(x*n)%Y for x in P+[A]]
   yield R,Q

def local(a,b,K,fees=True):
 A=a;B=b
 for i in range(K):
  n=(B+A-1)//A;n+=1-n%2
  Y=A*n-B
  if not Y or (not fees and gcd(Y,B)>1):return
  yield A,n,B
  A=Y;B*=n

def reachable(a,b,K,fees=False):
 V=[([[0]],[0])]
 for i,(A,n,B) in enumerate(local(a,b,K,fees)):
  if n*A-B<a:return
  H=[g for W,p in V for g in split(a,A,n,B,W,p)]
  yield (H,len(V),A,n,B)
  if not H:return
  V=H

def roots(a,b,c):
 return sorted({i%b for i in range(1,2*b,2) if (a*i*i+c)%(2*b)==0})

def abstract(O):
 S=[([[0]],[0])]
 counts=[]
 for i in range(len(O)-2):
  a,b,c=O[i:i+3];r=roots(a,b,c)
  S=[x for W,p in S for n in r for x in split(O[0],a,n,n*a-b,W,p)]
  counts.append(len(S))
 return counts

if __name__=='__main__':
 O=[8,11,16,13,16,11]
 actual=list(local(O[0],29709,5,False))
 assert [O[0]]+[a*n-b for a,n,b in actual]==O
 for i,(a,n,b) in enumerate(actual[:-1]):
  assert n%O[i+1] in roots(a,O[i+1],O[i+2])
 assert abstract(O)==[2,8,16,0]
 trace=[len(H) for H,*_ in reachable(8,29709,4)]
 assert len(trace)==4 and not trace[-1]
 print("heads",O,"signed root enumeration",abstract(O),"literal",trace)
