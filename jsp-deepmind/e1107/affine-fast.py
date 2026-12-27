"""快速寻找固定系数四项轨道，按整方向 (d,e) 计算插值分母。"""
import runpy,sys
from math import gcd
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache
globals().update({k:v for k,v in runpy.run_path('affine-scan.py').items() if not k.startswith('_')})

def fast(A,D,b,alist,m=1,start=(0,1),stop=None):
    S=sorted({F(e,d) for d in range(1,D+1) for e in range(-A,A+1)})
    N=len(S)
    ints=range(N)
    e=[i.numerator for i in S];d=[i.denominator for i in S]
    dist=[[e[i]*d[j]-e[j]*d[i] for j in ints] for i in ints]
    @lru_cache(None)
    def data(i,j,k):
        t=3*d[i]*d[j]*d[k]
        h=b*(e[i]*d[j]*d[k]+e[j]*d[k]*d[i]+e[k]*d[i]*d[j])+3*e[i]*e[j]*e[k]
        return (t,h)
    def check(u,x,p,q):
        g=gcd(p,q)
        p,q=p//g,q//g
        if gcd(q,d[x])>1: return
        l,k=need(F(p,q))
        if gcd(l,d[x])>1:return
        t=join(u,-e[x]*pow(d[x],-1,l)%l,l)
        if t:return t,(d[x],e[x],l,k)
    ss=set(alist)
    for i,j,k,l in combinations(ints,4):
        if e[i]>=0:break
        if e[l]<=0:continue
        t,h=data(j,k,l)
        t1,h1=data(i,k,l)
        t2,h2=data(i,j,l)
        t3,h3=data(i,j,k)
        lo=max(h1//t1,h3//t3)+1
        hi=min((h-1)//t,(h2-1)//t2)
        if lo>hi:continue
        for a in range(max(min(alist),lo),min(max(alist),hi)+1):
            if a not in ss:continue
            v=check(start,i,(h-t*a)*m,-3*dist[i][j]*dist[i][k]*dist[i][l])
            if not v: continue
            u,o=v
            v=check(u,j,(t1*a-h1)*m,3*dist[j][i]*dist[j][k]*dist[j][l])
            if not v: continue
            u,o1=v
            v=check(u,k,(h2-t2*a)*m,-3*dist[k][i]*dist[k][j]*dist[k][l])
            if not v: continue
            u,o2=v
            v=check(u,l,(t3*a-h3)*m,3*dist[l][i]*dist[l][j]*dist[l][k])
            if not v: continue
            u,o3=v
            out=[o,o1,o2,o3]
            assert formula((S[i],S[j],S[k],S[l]),b,a,m,start)==(u,out)
            yield a,u,out
            if stop and u[1]<=stop:
                ss.remove(a)
                if not ss:return
if __name__=='__main__':
    A,D,b,M=map(int,sys.argv[1:5])
    best={};ct={}
    for a,u,out in fast(A,D,b,range(M)):
        ct[a]=ct.get(a,0)+1
        if a not in best or best[a][0][1]>u[1]:best[a]=u,out
    for a in range(M):print(a,ct.get(a,0),best.get(a))
