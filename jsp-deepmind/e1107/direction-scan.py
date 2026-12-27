"""AZ 有理首项、标准分支：局部极小化与实区。"""
import runpy
globals().update({k:v for k,v in runpy.run_path("weight-model.py").items() if not k.startswith('_')})
def forms(u):
 a,b,c=u; d=round((a**3+b**3+c**3)**(1/3))
 assert d**3==a**3+b**3+c**3
 S,P,w,x,B,L,N=weighted(tuple(t**3 for t in u))
 z=[sub(v,B) for v in x]
 pad=lambda p,n:p+(0,)*(n-len(p))
 Q=[(*pad(mul(d,B),3),F(0),F(0),F(d))]+[(*pad(mul(v,r),3),*pad(mul(v,k),2),-F(v)) for v,r,k in zip(u,z,w)]
 allq=prim(sum(Q,()))
 return [allq[i:i+6] for i in range(0,len(allq),6)]
def eval4(Q,a,b,t):return [p*b*b+q*a*b+r*a*a+s*b*t+u*a*t+v*t*t for p,q,r,s,u,v in Q]
def norm4(Q,a,b,t):
 l=eval4(Q,a,b,t);g0=gcd(*l)
 return 0 if not g0 else sum(x**3 for x in l)//g0**3
def find(Q,p,N):
 for a,b,t in product(range(N),repeat=3):
  if (a or b) and norm4(Q,a,b,t)%p:return (a,b,t)
def real(Q,N):
 for a,b,t in product(range(-N,N+1),range(0,N+1),range(-N,N+1)):
  l=eval4(Q,a,b,t)
  if min(l)>0 and sum(x**3 for x in l)!=sum(x**3 for x in eval4(Q,a,b,t+1)):
   return a,b,t
if __name__=="__main__":
 for u in [(3,4,5),(1,12,-10),(2,16,-9),(7,14,-12),(1,6,8),(3,36,-27)]:
  try:Q=forms(u)
  except AssertionError:continue
  print(u,'2',find(Q,2,32),'3',find(Q,3,32),'5',find(Q,5,8),'real',real(Q,12))


def searchp(Q,p,max_depth=15,max_checks=20000):
 cnt=0
 candidates=[(0,0,0)];scale=1
 for d in range(max_depth):
  bad=[]
  for o in candidates:
   # extra digits may be needed if all derivatives divisible by p
   for a,b,t in product(range(p),repeat=3):
    pt=[i+scale*j for i,j in zip(o,(a,b,t))]
    if not any(pt):continue
    cnt+=1
    if cnt>max_checks:return 'too many'
    l=eval4(Q,*pt);g0=gcd(*l)
    if g0 and (sum(x**3 for x in l)//g0**3)%p:return tuple(pt)
    if g0%(scale*p)==0:bad.append(pt)
  if not bad:return None
  candidates=bad;scale*=p
 return '?'
def tax(N):
 small={}
 for b in range(1,N+1):
  for a in range(1,b):
   x=a**3+b**3
   if x in small:
    for c,d in small[x]:
     if gcd(a,b,c,d)==1:yield (c,d,-a)
   small.setdefault(x,[]).append((a,b))
 for a in range(1,N+1):
  for b in range(a+1,N+1):
   x=b**3-a**3
   if x in small:
    for c,d in small[x]:
     if a<=c and gcd(a,b,c,d)==1:yield (a,c,d)


def compose(Q,x,y,z):
 X=eval4(Q,*x);Y=eval4(Q,*y);Z=eval4(Q,*z)
 def pair(x,y,X,Y):
  W=eval4(Q,*(i+j for i,j in zip(x,y)))
  return [w-a-b for w,a,b in zip(W,X,Y)]
 r=list(zip(Y,pair(x,y,X,Y),X,pair(y,z,Y,Z),pair(x,z,X,Z),Z))
 return [tuple(i for i in row) for row in r]
def simple(Q,p):
 M=[(1,0,0),(0,1,0),(0,0,1)]
 for level in range(12):
  g0=gcd(*(j for row in Q for j in row))
  Q=[tuple(i//g0 for i in row) for row in Q]
  for a,b,t in product(range(4),repeat=3):
   if norm4(Q,a,b,t)%p:return tuple(a*x+b*y+t*z for x,y,z in zip(*M))
  pts=[(a,1,t) for a in range(p) for t in range(p)] + [(1,0,t) for t in range(p)]+[(0,0,1)]
  good=[]
  for v in pts:
   if any(x%p for x in eval4(Q,*v)):continue
   if norm4(Q,*v)%p:return tuple(sum(x*y for x,y in zip(v,r)) for r in zip(*M))
   good.append(v)
  if not good: return None
  x=good[0]; y=None
  def cross(a,b):return tuple((a[i-2]*b[i-1]-a[i-1]*b[i-2])%p for i in range(3))
  for v in good:
   if any(cross(x,v)):y=v;break
  basis=[(1,0,0),(0,1,0),(0,0,1)]
  r=[x]
  if y is None:
   i=x.index(1);r+=[tuple(p*v for v in w) for j,w in enumerate(basis) if j!=i]
  else:
   n=cross(x,y);j=next(i for i,v in enumerate(n) if v)
   if any(sum(a*b for a,b in zip(n,v))%p for v in good):return 'split'
   r+=[y,tuple(p*v for v in basis[j])]
  M=[tuple(sum(i*j for i,j in zip(a,b)) for b in zip(*M)) for a in r]
  Q=compose(Q,*r)
 return '?'

