"""AZ: 一正三负归一化配方的二元齐次多项式 gcd 试验，使用精确分数。"""
from fractions import Fraction as F
from functools import reduce
from math import lcm,gcd
from itertools import product
def trim(r):
 r=list(r)
 while r and r[-1]==0:r.pop()
 return tuple(r)
def add(*poly):
 l=max(map(len,poly))
 return trim(sum(a[i] for a in poly if i<len(a)) for i in range(l))
def mul2(a,b):
 r=[0]*(len(a)+len(b))
 for i,u in enumerate(a):
  for j,v in enumerate(b):r[i+j]+=u*v
 return trim(r)
def mul(*args):
 return reduce(mul2,[a if isinstance(a,tuple) else (F(a),) for a in args])
def sub(a,b): return add(a,mul(-1,b))
def divide(a,b):
 assert b
 r=()
 while a and len(a)>=len(b):
  q=(0,)*(len(a)-len(b))+(F(a[-1],b[-1]),)
  r=add(r,q);a=sub(a,mul(q,b))
 return r,a
def div(a,b):
 x,y=divide(a,b)
 assert not y,(a,b,x,y)
 return x
def g(a,b):
 while b:a,b=b,divide(a,b)[1]
 return div(a,(a[-1],)) if a else ()
def prim(a):
 b=[int(x*lcm(*(v.denominator for v in a))) for x in a]
 return tuple(x//gcd(*b) for x in b)
def weighted(U):
 l=[F(u,sum(U)) for u in U]
 a=(0,F(1));b=(F(1),)
 w=[a,b,mul(-1/l[2],add(mul(l[0],a),mul(l[1],b)))]
 def av(f):return add(*(mul(z,f(i)) for i,z in enumerate(l)))
 S=av(lambda i:mul(w[i],w[i]));P=av(lambda i:mul(w[i],w[i],w[i]))
 d=[mul(F(1,24),add(mul(4,x,x),mul(-5,x,add(*w)),mul(5*(1+1/y),S))) for x,y in zip(w,l)]
 B=div(av(lambda i:mul(d[i],sub(d[i],mul(w[i],w[i])))),S)
 X=[sub(u,B) for u in d]
 L=mul(3,av(lambda i:mul(w[i],X[i],X[i])))
 N=add(mul(B,B,B),av(lambda i:mul(X[i],X[i],X[i])))
 return S,P,w,d,B,L,N
if __name__=='__main__':
 for u in [(1,1,1),(1,1,2),(1,1,3),(1,1,5),(1,2,3),(1,2,4),(1,2,5),(8,27,64),(1,6,8),(1,6,-2),(1,6,-3),(1,6,-4),(1,6,-5)]:
  S,P,w,d,B,L,N=weighted(u)
  print(u,'gcd',prim(g(N,L)),'L',prim(L),'N',prim(N),'B',prim(B))

