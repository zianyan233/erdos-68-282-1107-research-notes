"""AB: 有限置换逐样本不等式、非周期终端及截断波动，均仅作核查。"""
import math
from fractions import Fraction as F
from random import Random
from statistics import mean, pstdev
from itertools import product
from functools import lru_cache
A=lru_cache(None)(math.factorial)
def d(i):return A(i)-1

def distance(a,b):
    t=(a-b)%1
    return min(t,1-t)

def last(n,x):
    while x>=d(n):
        x+=n*(x%d(n))
        n+=1
    return F(x,A(n))

def trace(n,K,x):
    for i in range(n,n+K):
        r=x%d(i)
        yield F(r,d(i))
        x+=i*r

def test(n,K,R,scale,exhaust,rep,rnd):
    D=math.prod(d(i) for i in range(n,n+K))
    b=23;h=A(n)**scale
    assert math.gcd(h,D)==1
    # 误差应控制到 D^{-1} 以下；用定点分母 den 而非只截断几个频率。
    den=10000*n*n*D*A(n+K+2)
    j=n+K; num=0
    while d(j)<=den:
        num+=den//d(j);j+=1
    lambdas=[F(num,den)]
    for i in reversed(range(n,n+K)):
        num+=den//d(i)
        lambdas.append(F(num,den))
    lambdas.reverse()
    tab=[[int(F(z,R)/l) for z in range(R)] for l in lambdas]
    def go(u,x):
        v=x;z=[0]*(K+1)
        for i in reversed(range(K+1)):
            lam=lambdas[i]
            z[i]=(u[i]+R*v*lam.numerator//lam.denominator)%R
            v+=tab[i][u[i]]
        return v,tuple(z[:1]+[(z[0]-a)%R for a in z[1:]])
    ts=list(product(range(R),repeat=K+1)) if exhaust else [
        tuple(rnd.randrange(R) for _ in range(K+1)) for _ in range(rep)]
    maxerr=maxb=F(0);counter=False;seen=set()
    for u in ts:
        t=7 if exhaust else rnd.randrange(D)
        p=b+h*t
        x0=(p-sum(T[j] for T,j in zip(tab,u)))%D
        v,w=go(u,x0)
        assert (p-v)%D==0 and v>0
        a=list(trace(n,K,v))
        assert a==list(trace(n,K,p))
        err=max(distance(y,F(j,R)) for y,j in zip(a,w[1:]))
        maxerr=max(maxerr,err*n)
        assert err*n<=11
        eb=distance(last(n,v),F(w[0],R))
        maxb=max(maxb,eb*n)
        assert eb*n<=8
        if not counter:
            y=last(n,p)
            if 8<n*distance(y,F(w[0],R)):
                counter=True
                print('nonperiodic B example',n,K,R,'u=',u,'t=',t if t<100 else '(large)',
                      'rolled',round(float(last(n,v)),6),'actual',round(float(y),6))
        if exhaust:
            _,ww=go(u,b)
            seen.add(ww)
    if exhaust: assert len(seen)==len(ts)
    print('n,K,R',n,K,R,'samples',len(ts),'max n*err %.6g n*enderr %.6g'%
          (float(maxerr),float(maxb)),'fixed-x perm count',len(seen))
    return counter

def moment(n,J,size,rnd):
    # 真整数相位，权重截在 J+20；长度取 (J+1)! J^2，不依赖 h=1 的 CRT 周期。
    c=F(0); weights=[]
    for i in reversed(range(n,J+21)):
        c=F(d(i),d(i+1))*(1+c)
        if i<=J: weights.append(float(1-i*c))
    weights.reverse()
    row=[(i,d(i),w) for i,w in zip(range(n,J+1),weights)]
    s=sum(weights)/2
    scale=math.sqrt(sum(w*w for w in weights)/12)
    z=[]
    h=A(J+1)*J*J
    for _ in range(size):
        x=rnd.randrange(h)
        y=0.0
        for i,a,w in row:
            r=x%a;y+=w*(r/a);x+=i*r
        z.append((y-s)/scale)
    z.sort()
    ks=max(max(abs(.5*math.erfc(-x/math.sqrt(2))-i/size),
               abs(.5*math.erfc(-x/math.sqrt(2))-(i+1)/size)) for i,x in enumerate(z))
    print('truncated n=%d J=%d size=%d mean=%.5f sd=%.5f KS=%.5f'%(n,J,size,mean(z),pstdev(z),ks))

if __name__=='__main__':
    rnd=Random(680026)
    assert test(100,1,101,2,True,0,rnd)
    assert test(120,4,149,3,False,200,rnd)
    assert test(180,7,227,1,False,80,rnd)
    for n in (40,100,160):
        moment(n,3*n,5000,rnd)
