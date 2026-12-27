# 三条原始权的可行性，奇部只允许 5³ 及 ±1 mod5 的平方充分数
import sys,math,bisect
from math import gcd
D=int(sys.argv[1])
n=math.isqrt(D)
isprime=bytearray([1])*(n+1)
for p in range(2,math.isqrt(n)+1):
 if isprime[p]:isprime[p*p::p]=bytearray((n-p*p)//p+1)
ps=[p for p in range(7,n+1) if isprime[p] and p%5 in (1,4)]
def gen(l,z):
 yield z
 for i in range(l,len(ps)):
  w=z*ps[i]**2
  if w>D:break
  while w<=D:
   yield from gen(i+1,w)
   w*=ps[i]
odds=sorted([x for d in (1,125) for x in gen(0,d)])
os=set(odds)
print("bound",D,"count",len(os),flush=True)
def pos(j,k):
 A,B,C=3*j+2*k,k,3*j+k
 if A*B*C*j*(j+k)*(2*j+k)==0:return []
 a,b,c=j,2*j+k,-j-k
 roots=sorted([(-d+t*math.sqrt(5)*d)/2 for d in [j,-b,-c] for t in [1,-1]])
 def vals(u):return (A*(u*u+a*u-a*a),B*(b*b+b*u-u*u),C*(c*c+c*u-u*u))
 return [(l,r) for l,r in zip(roots,roots[1:]) if r>l and min(vals((l+r)*.5))>0]
def record(A,B,C):
 if A<0 or not gcd(A,abs(B))==1 or not gcd(A,abs(C))==1 or B==C or (B-C)%3:return
 s=(B&-B).bit_length()-1
 j=(C-B)//3
 v=pos(j,B)
 if not v:return
 f=(81*j**6+243*j**5*B+315*j**4*B**2+225*j**3*B**3+93*j*j*B**4+21*j*B**5+2*B**6)*B
 w=A*C*(B>>s)
 print(s,f*pow(abs(w),-1,8)%8,A,B,C,j, 'interval',v[0],flush=True)
def test(x,y,s):
 B=y*2**s
 if x+B in os:record(x+B,B,x);record(x,B+x-x,-B+x) if x-B in os else None
 if B-x in os and 0<B-x<x:record(x,B,x-B);record(B-x,B,-x)
 if x-B in os:record(x-B,-B,x);record(x,B,x-B)
for s in range(1,n.bit_length()*2+1):
 if (1<<s)>D:break
 print('s',s,flush=True)
 for y in odds[:bisect.bisect_right(odds,D>>s)]:
  for x in odds:test(x,y,s)
