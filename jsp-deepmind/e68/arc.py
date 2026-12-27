"""AJ：阶乘切口与倒数平方差分；只拿对数显示数量级。"""
from fractions import Fraction as Q
from itertools import product
from math import log, sqrt, factorial as fac, lcm, gcd
from crown import primes,fv,vp

def probe():
    count=0
    for P in [9,17,35,92]:
        for k in range(5):
            for h in product(range(1,4),repeat=k):
                if sum(h)>P:continue
                a=P**(2+k)+5
                f=[Q(a,(P+x)**2) for x in range(2*P)]
                for s in h:f=[u-v for u,v in zip(f,f[s:])]
                for x in range(P-1):
                    assert 0<f[x]<=Q(a*(3*(2+k))**k,P**(2+k))
                    assert f[x]-f[x+1]>=Q(a,(3*P)**(3+k))
                    count+=1
    print("mixed samples",count)
    for P in [64,256,1024,4096]:
        for k in [0,1,3,5]:
            a=P**(2+k)+P//3
            J=3
            loc=[x for x in range(P) if (-a)%(P+x)**2<=P*J]
            assert all(Q((-a)%(P+x)**2,(P+x)**2)<=Q(J,P) for x in loc)
            print('square hits P k count',P,k,len(loc))

def fcalc(n,m):
    Y=fac(n);T=1;H=Q(0);K={};b=[];rem=Q(0)
    for j in range(2,n+1):
        T*=j
        if n<=150 or j<=m:H+=Q(1,T-1)
        if j<=m:continue
        t=T;k=1
        while t<=Y:
            b.append(t)
            t*=T;k+=1
        K[j]=k-1
        if n<=150:rem+=Q(1,(T-1)*(t//T))
    L=lcm(*b)
    U=H-rem if n<=150 else H+Q(sum(L//k for k in b),L)
    assert (U-sum((Q(1,fac(j)-1) for j in range(2,m+1)),Q(0)))==Q(sum(L//k for k in b),L)
    D=(Y*U).denominator
    if n<=150:assert 0<Y*rem<2*n
    for c in [Q(5,4),Q(126,101),Q(529,421),U+Q(1,Y),H,H+Q(1,fac(n+1)-1)]:
        z=Y*(c-U)
        assert z and D<=c.denominator*z.denominator and z.denominator<=D*c.denominator
        r=(c-U+Q(1,Y))/(c-U)
        assert r.denominator==abs(z.numerator)
        assert max(abs(r.numerator),r.denominator)==z.denominator*max(abs(z+1),abs(z))
        assert (c-U).denominator==z.denominator*gcd(Y,(c-U).denominator)
    good=eq=0;drop=[]
    for p in primes(min(n,43)):
        E=[(k*fv(i,p),i) for i,k in K.items()]
        best=max(E)[0];I=[i for e,i in E if e==best]
        if len(I)==1:
            good+=1
            assert vp((U-sum((Q(1,fac(j)-1) for j in range(2,m+1)),Q(0))).denominator,p)==best
        elif m+1 in I:
            for j in I[1:]:
                e=fv(m+1,p);f=fv(j,p)
                if e==f:continue
                assert (K[m+1]*(f-e))%f==0
                eq+=1
        if best and vp((U-sum((Q(1,fac(j)-1) for j in range(2,m+1)),Q(0))).denominator,p)<best:
            drop.append((n,m,p,I))
    return [round(log(v)/log(Y),6) for v in (L,U.denominator,D)],good,eq,drop

if __name__=='__main__':
    probe()
    G=E=C=0;ds=[]
    for n in [*range(8,127),200,350,600,1200]:
        s=log(fac(n));m=max(2,int(sqrt(s)/log(s)))
        for j in (set([m,int(sqrt(n)),min(8,n//2)]) if n<=150 else [m]):
            exps,g,e,d=fcalc(n,j)
            C+=1;G+=g;E+=e;ds.extend(d)
            if n>=200 and m==j:print("n m log(lcm,U.den,D)/s",n,m,*exps)
    print("factorial cuts",C,"unique",G,"ties mentioning a",E,"drops",len(ds),"samples",ds[:4])
    assert E and ds
