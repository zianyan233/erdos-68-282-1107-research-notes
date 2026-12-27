from math import gcd,isqrt
def base(X,allow={2}):
 P=[]
 for p in range(2,int(X**(1/3))+3):
  if not any(p%d==0 for d in P if d<=isqrt(p)):
   P.append(p)
 def generate(a,i):
  yield a
  for j in range(i,len(P)):
   p=P[j]
   b=a*(p if p in allow else p**3)
   if b>X: 
    if p<max(allow):continue
    break
   while b<=X:
    yield from generate(b,j+1)
    b*=p
 return sorted(generate(1,0))
if __name__=='__main__':
 L=base(10**12)
 print(len(L))
 S=set(L);L1=[x for x in L if x%3==1];L2=[x for x in L if x%3==2]
 print(len(L1),len(L2))
 for U in [L1,L2]:
  for i,a in enumerate(U):
   if a>5*10**11:break
   for b in U[i+1:]:
    if (a+b) in S and gcd(a,b)==1:print(a,b,a+b)
