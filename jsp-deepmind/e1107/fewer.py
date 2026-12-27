"""[-1,1] 正有理求积，度数 r、节点数 r-1，镜面对称。"""
import sys
from fractions import Fraction as F
from math import gcd, lcm, isqrt
from itertools import combinations
def P(S):
    p=[1]
    z=0
    for u in S:
        a,b=u.numerator**2,u.denominator**2
        p=[a*v-b*w for v,w in zip(p+[0],[0]+p)]
    return p
def find(r,n,maxv=F(1),posonly=True,prefix=()):
    k=(r-1)//2
    assert r>=5
    d=3 if r%2==0 else 1
    M=lcm(*(2*j+1 for j in range((r//2)+1)))
    mu=[M//(d+2*j) for j in range(k+1)]
    A=sorted(set(F(i,j) for j in range(1,n+1) for i in range(1,int(j*maxv)+1) if gcd(i,j)==1 and F(i,j) not in prefix))
    def weight(S):
        t=P(S)
        return sum(v*(M//(2*i+d)) for i,v in enumerate(t))
    count=0
    for subset in combinations(A,k-1-len(prefix)):
        s=prefix+subset
        p=P(s)
        a=sum(c*v for c,v in zip(p,mu[1:]))
        b=sum(c*v for c,v in zip(p,mu))
        if a*b<=0:continue
        y=isqrt(a*b)
        if y*y!=a*b:continue
        u=F(y,abs(b))
        if not u or u in s:continue
        T=sorted(s+(u,))
        if u.denominator<=n and u<=maxv and s and u<max(s) and u not in prefix:continue
        count+=1
        xs=([-v for v in T[::-1]]+([F(0)] if r%2==0 else [])+T)
        wt=[]
        for i,x in enumerate(xs):
            c=[1];h=1
            for j,z in enumerate(xs):
                if i==j: continue
                h*=x-z
                c=[v-z*w for v,w in zip([0]+c,c+[0])]
            wt.append(sum(v/F(j+1) for j,v in enumerate(c) if j%2==0)/h)
        assert all(sum(w*x**j for w,x in zip(wt,xs))==F(1-j%2,j+1) for j in range(r+1))
        if min(wt)>0 or not posonly:
            print(r,'at',n,'/',count,'nodes',*[str(x) for x in T],'weights',*[str(w) for w in wt[len(wt)//2:]],flush=True)
            return T,wt
    print('miss',r,n,count,flush=True)
if __name__=='__main__':
    for a in sys.argv[1:]:
        r,n=map(int,a.split(','))
        find(r,n)
