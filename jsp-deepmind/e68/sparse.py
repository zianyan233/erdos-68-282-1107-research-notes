"""精确稀疏两阶模窗；支持与未压缩 F_N 直接交叉校验。"""
from math import factorial,log
from fractions import Fraction

def sparse(N,cross=False):
    assert N>=5
    M=factorial(N)
    r=N*(N-1)
    T=M//r
    a=1; l=0; f=0; idx=[]
    for i in range(2,N+1):
        a*=i
        k=(N-2)//i
        D=a**k*(a-1)
        b=M//D
        if b:idx.append(i)
        l+=b
        if cross:
            assert T%a**k==0
            y=M//(a-1)
            assert (y-b)%r==0
            f+=y
    c=(-l)%r
    if cross:assert c==(-f)%r
    return c,len(idx)

def check(N):
    outs=0
    windows=[]
    border=[]
    for t in range(5,N+1):
        b,k=sparse(t,cross=True)
        if b>t-2:outs+=1
        else: windows.append(t)
        if b==0 or b==t-2:border.append((t,b))
    print('N',N,'both formulas ok; outside upper',outs,'inside',windows[:30], 'boundary',border[:20])

def count(N):
    # 单调区间精确二分，不计算每一商。输出中的小数只用于对照渐近。
    M=factorial(N)
    b=0;i=2
    while i<=N:
        k=(N-2)//i
        j=(N-2)//k if k else N
        lo=i;hi=j+1
        while lo<hi:
            u=(lo+hi)//2
            x=factorial(u)
            if x**k*(x-1)<=M:lo=u+1
            else:hi=u
        b+=lo-i
        i=j+1
    return b

if __name__=='__main__':
    check(500)
    for n in [100,300,1000,3000,10000,30000]:
        b=count(n)
        if n<=3000:assert b==sparse(n)[1]
        print('N',n,'B',b,'density',round(b/n,5),'relative',round(2*b*log(n)/(n*log(log(n))**2),5),flush=True)
