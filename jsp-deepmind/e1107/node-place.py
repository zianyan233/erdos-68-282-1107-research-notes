"""度 r 的 ≤r−1 点求积，点允许在射影无穷；检验两矩的必要条件。"""
import sys, itertools
from math import lcm
def prod(roots):
    a=[1]
    for x,y in roots:
        a=[x*u-y*v for u,v in zip(a+[0],[0]+a)]
    return a

def check(r,p,depth,cap=50000):
    W=lcm(*range(1,r+2))
    mu=[W//(i+1) if i%2==0 else 0 for i in range(r+1)]
    def ev(roots):
        a=prod(roots)
        return tuple(sum(v*l for v,l in zip(a,M)) for M in (mu,mu[1:]))
    def rank2(roots):
        first=None
        for node in set(roots):
            u=list(roots);u.remove(node)
            v=ev(u+([(0,1)] if node[0]==1 and node[1]%p==0 else [(1,0)]))
            if v[0]%p or v[1]%p:
                if first and (v[0]*first[1]-v[1]*first[0])%p:return True
                first=v
        return False
    def nodes(x,h):
        a,b=x
        if b==1:return [(a+i*h,1) for i in range(p)]
        return [(1,b+i*h) for i in range(p)]
    def step(arr,h):
        if arr==None:
            yield from itertools.combinations_with_replacement([(j,1) for j in range(p)]+[(1,0)],r-1);return
        for roots in arr:
            b=[]
            for node,c in itertools.groupby(roots):
                b.append(itertools.combinations_with_replacement(nodes(node,h),len(list(c))))
            for t in itertools.product(*b):
                yield sum(t,())
    a=None
    counts=[];h=1
    for k in range(depth):
        b=[];n=0
        for roots in step(a,h):
            n+=1
            if n>cap:return ['large',counts,'at',k+1,'prop',len(b)]
            v=ev(roots)
            if v[0]%(h*p) or v[1]%(h*p):continue
            if k==0 and rank2(roots):return ['liftable',roots]
            b.append(roots)
        counts.append(len(b))
        if not b:return ['impossible',counts]
        a=b;h*=p
    return ['passes',counts,a[0]]
if __name__=='__main__':
    for r in map(int,sys.argv[1:]):
        for p in [2,3,5,7,11,13,17]:
            v=check(r,p,5)
            print(r,p,*v,flush=True)
            if v[0]=='impossible':break
