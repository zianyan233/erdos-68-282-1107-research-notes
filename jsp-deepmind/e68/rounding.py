"""W：相位、误差及 W1–W5 有限层检验。整数等式不用浮点。"""
import math
from math import factorial as fac, isqrt, lgamma, log, exp, sqrt, ceil, floor
from fractions import Fraction as Q

def exact(N):
    tab=[fac(i) for i in range(2*N+1)]
    failures=[];peak=(0,0)
    for n in range(2,N+1):
        M=tab[n];R=B=0; e=0
        # e/2^50 包围 E；每项误差 < 1/2^50
        D=2**50
        for i in range(2,n+1):
            A=tab[i];d=A-1
            b=(M+d//2)//d;r=M-d*b
            assert 2*abs(r)<=d and abs(r)<=M//A
            z=M%(A*d)
            assert abs(r)*A==min(z,A*d-z)
            B+=b;R+=d*b*b;e+=r*r*D//d
        # W1 在有理网格上的独立核验
        alt=sum(M*M*D//(tab[i]-1) for i in range(2,n+1))-2*B*M*D+R*D
        assert abs(e-alt)<n
        assert (4*n*(e+n))**2<= 2*M*((n+10)*D)**2
        U=1;Z=0
        for k in range(n+1,2*n+1):U*=k;Z=Z*k+1
        assert M*U==tab[2*n]
        G=M*Z//U
        low=sum(M*M*D//(tab[i]-1) for i in range(n+1,2*n+1))-G*D
        # 余下尾 M²T_{2n}<1；先用正性和此上界
        assert 0<=low and low+n<2*D
        g=(R-G)%M
        if g<=3 or (4*n*(g-3))**2<=2*M*(n+10)**2: failures.append(n)
        if n<=32:
            H=sum(Q(1,tab[i]-1) for i in range(2,n+1))
            En=sum(Q((M-(tab[i]-1)*((M+(tab[i]-1)//2)//(tab[i]-1)))**2,tab[i]-1)
                   for i in range(2,n+1))
            assert R==En-M*M*H+2*M*B
            assert G==floor(sum(Q(M*M,tab[i]) for i in range(n+1,2*n+1)))
        if n>=50:
            val=e/(D*isqrt(M))
            peak=max(peak,(val,n))
    print('exact',N-1,'g within rational cap',failures,'peak E/sqrtM n>=50',peak)
    # 有限假命题反例：超界一次不代表无理。令 S*=H_{2n} 为有理，直到 2n 原项全同。
    assert any(i not in failures for i in range(3,N+1))

def freq(u):
    # λ{v: ψ(exp v)>u}/2，分成每个整数的两个半格
    L=0
    def good(z):return z>0 and (z-round(z))**2>u*sqrt(z)
    for j in range(ceil(1/(16*u*u))+1):
        if not good(j+.5):continue
        a,b=j,j+.5
        for _ in range(60):
            c=(a+b)/2
            if good(c):b=c
            else:a=c
        left=b; a,b=j+.5,j+1
        for _ in range(60):
            c=(a+b)/2
            if good(c):a=c
            else:b=c
        L+=log(a/left)
    return L/2

def psi(v):
    if v>25:return 0 # <10^-6；只统计 >=0.05
    if v<-20:return 0
    z=exp(v)
    return (z-round(z))**2/sqrt(z)

def statistical(N):
    # 仅展示 W5 主项。i>100 时 log(A_i d_i) 可由 2 lgamma(i+1) 代替。
    us=(.05,.1,.2,.3,.35);obs=[0]*len(us);peak=(0,0)
    i=100
    for n in range(200,N+1):
        y=lgamma(n+1)
        while 2*lgamma(i+2)<y:i+=1
        val=sum(psi(y-2*lgamma(j+1)) for j in range(i-1,i+3))
        if val>peak[0]:peak=(val,n)
        for m,u in enumerate(us):obs[m]+=val>u
    print('float',N,'max',peak,'u logN count/N vs limit')
    for u,o in zip(us,obs):
        print('%.3f %.6f %.6f'%(u,o*log(N)/N,freq(u)))
if __name__=='__main__':
    exact(320)
    statistical(100000)
    statistical(1000000)
