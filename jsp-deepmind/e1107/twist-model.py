"""AZ 变权局部检验，权值不必立方。"""
import runpy
globals().update({k:v for k,v in runpy.run_path("direction-scan.py").items() if not k.startswith('_')})
def forms0(u):
 a,b,c=u
 S,P,w,x,B,L,N=weighted(u)
 z=[sub(v,B) for v in x]
 pad=lambda p,n:p+(0,)*(n-len(p))
 Q=[(*pad(B,3),F(0),F(0),F(1))]+[(*pad(r,3),*pad(k,2),-F(1)) for r,k in zip(z,w)]
 allq=prim(sum(Q,()))
 return [allq[i:i+6] for i in range(0,len(allq),6)]
def pr(k):
 s=set();p=2
 while p*p<=k:
  if k%p==0:
   s.add(p)
   while k%p==0:k//=p
  p+=1
 if k>1:s.add(k)
 return s
def value(U,Q,a,b,t):return [w*x**3 for x,w in zip(eval4(Q,a,b,t),U)]
def local(U,Q,p,pts):
 for a,b,t in pts:
  if a==b==0:continue
  v=value(U,Q,a,b,t)
  d=gcd(*v)
  if not d or (sum(v)//d)%p==0:continue
  if all((x//d)%p!=0 or (x//d)%p**3==0 for x in v):return (a,b,t)
def pts(N):
 for k in range(1,N):
  for a,b in product(range(k+1),repeat=2):
   yield k,a,b
   if a<k:yield a,k,b
   if a<k and b<k:yield a,b,k
def findgood(u,N=10):
 U=[sum(u),*u];Q=forms0(u)
 C=gcd(*(sum(value(U,Q,*v)) for v in product(range(7),range(7),range(2))))
 bad=pr(C)|pr(U[0]*U[1]*U[2]*U[3])
 l={}
 for p in sorted(bad):
  v=local(U,Q,p,pts(N))
  if not v: return
  l[p]=v
 return l
def goodreal(u):
 Q=forms0(u);U=[sum(u),*u]
 for a,b,t in product(range(-6,7),range(0,7),range(-6,7)):
  z=value(U,Q,a,b,t)
  if min(z)>0 and sum(z)!=sum(value(U,Q,a,b,t+1)):
   return a,b,t
def case(maxu):
 for s in range(3,maxu+1):
  for a in range(1,s//3+1):
   for b in range(a,(s-a)//2+1):
    c=s-a-b
    if gcd(a,b,c)==1:yield a,b,c
if __name__=="__main__":
 from sys import argv
 for u in case(int(argv[1])):
  l=findgood(u,int(argv[2]))
  if l:
   r=goodreal(u)
   print(u,l,r,flush=True)

