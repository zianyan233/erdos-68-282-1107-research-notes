from fractions import Fraction as F
import sys
from itertools import combinations
def valuation(x,p):
    if x==0:return 10000
    a,b=x.numerator,x.denominator
    v=0
    while a%p==0:v+=1;a//=p
    while b%p==0:v-=1;b//=p
    return v

def moments(n):
    return [F(n+1,n+1-j) for j in range(n+1)]

def poly(xs):
    c=[F(1)]
    for x in xs:
        c=[v-x*u for v,u in zip([0]+c,c+[0])]
    return c
def wt(n,xs):
    M=moments(n)
    c=poly(xs)
    a=sum(x*y for x,y in zip(M,c))
    b=sum(x*y for x,y in zip(M[1:],c))
    if not a or b/a in xs: return
    xs=list(xs)+[b/a]
    ds=[]
    for i,x in enumerate(xs):
        zs=xs[:i]+xs[i+1:]
        N=sum(t*u for t,u in zip(M,poly(zs)))
        d=N
        for y in zs:d/=x-y
        ds.append(d)
    return xs,ds
def search(r,p,T=8):
    want=set(range(1,r))
    L=list(dict.fromkeys(t for j in range(T+1) for t in [F(j),F(-j),F(1,j or 1),F(-1,j or 1),F(j,p),F(j,p*p)]))
    for xs in combinations(L,r-1):
        z=wt(r,xs)
        if not z:continue
        xs,ds=z
        vs=[valuation(d,p) for d in ds]
        for e in sorted(list(want)):
            if all(v+e==0 or v+e>=r for v in vs):
                print(r,p,e,*[','.join(map(str,u)) for u in (xs,ds,vs)])
                want.remove(e)
        if not want:break
    if want:print(r,p,'missing',sorted(want))
if __name__=='__main__':
    r,P,T=map(int,sys.argv[1:])
    for p in range(2,P+1):
        if all(p%q for q in range(2,p)):search(r,p,T)
