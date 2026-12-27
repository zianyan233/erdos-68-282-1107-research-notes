from math import *
from builtins import pow
from itertools import product
def pp(t):
 return [p for p in range(2,t+1) if all(p%d for d in range(2,isqrt(p)+1))]
def unit(p):
 if p==3: return [1,2,4]
 if p%3==2:return [1]
 j=next(x for x in range(2,p) if pow(x,(p-1)//3,p)!=1)
 return [1,j,j*j]
def G(p,a):
 if p==3:return (1+2*cos(2*pi*a/9))/3
 if p%3==2:return 0
 return sum(cos(2*pi*(a*pow(j,3,p)%p)/p) for j in range(p))/p
def F(p,s,g):
 if s<=0:return 1
 k,r=divmod(s-1,3)
 if p==3:
  return (0,g,1/3)[r]/p**k
 return (g,1/p,1/p)[r]/p**k
def weights(p,c):
 b=c.get(p,1)
 return [1,b*p**(-4/3),b*p**(-5/3)]
def prob(p,c):
 w=weights(p,c)
 return [v/sum(w) for v in w]
def phi(p,s): return p**s-p**(s-1) if s else 1
def loc(p,c):
 gs=[G(p,a) for a in unit(p)]
 elist=prob(p,c)
 def h(s):
  return sum(u*(sum(abs(F(p,s-e,g))**6 for g in gs)/len(gs))**(1/6) for e,u in zip([0,4,5],elist))
 def fixed(s):
  return sum(sum(u*F(p,s-e,g) for e,u in zip([0,4,5],elist))**6 for g in gs)/len(gs)
 return (sum(phi(p,s)*h(s)**6 for s in range(32)),sum(phi(p,s)*fixed(s) for s in range(32)))
def diag(B,c):
 return 6*(prod(sum(weights(p,{k:v**2 for k,v in c.items()}))/sum(weights(p,c))**2 for p in pp(B))/gamma(4/3))**3
if __name__=="__main__":
 for b in [1,0.5,0.25,0]:
  c={2:b,3:b,5:0.8,7:0.8}
  print(b,diag(37,c))
  l=[loc(p,c) for p in pp(200)]
  print("first",l[:6],"products",prod(x for x,y in l),prod(y for x,y in l))
