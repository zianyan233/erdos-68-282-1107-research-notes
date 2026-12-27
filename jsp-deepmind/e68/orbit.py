"""N2 的全整数运行；仅输出小数用于量级显示，不用浮点判定。"""
from fractions import Fraction as F
from math import factorial as fac, gcd
from sys import argv

def forward(n,x):
    a=fac(n); i=n; v=x
    while not 0<=v<a-1:
        q,r=divmod(v,a-1)
        v+=i*r
        i+=1; a*=i
        assert x<=v<=x+a
    return i,v,a

def backward(n,b):
    i=n; a=fac(n)
    while a%b.denominator or (v:=a*b.numerator//b.denominator)>=a-1:
        i+=1; a*=i
    while i>n:
        a//=i; i-=1
        v-=i*((v*pow(i+1,-1,a-1))%(a-1))
    return v

def check_inv():
    vals=sorted({F(k,d) for d in range(1,100) for k in range(d)})
    for n in range(2,14):
        for b in vals:
            x=backward(n,b); _,v,a=forward(n,x)
            assert b*a==v
        for x in range(-10000,10001):
            _,v,a=forward(n,x)
            assert backward(n,F(v,a))==x
    a=1
    for i in range(2,3001):
        a*=i
        assert gcd(a-1,i+1)==1
    print('inverse grid',len(vals)*12,'integer starts',20001*12,'coprime through',i,flush=True)

def grid(n):
    m=fac(n); a=1
    for i in range(2,n+1):
        a*=i; m*=a-1
    return m

def test(n,b=1,cross=True):
    m=b*grid(n); a=fac(n); v=m; i=n; z=0
    while v>=a-1:
        q,r=divmod(v,a-1)
        z+=q; v+=i*r
        i+=1; a*=i
        assert m<=v<=m+a
    assert i<=n+4*(n+1)**2+2
    good=(n-1)*v+4*(a-1)<=(n-1)*(a-1)
    flag='-'
    if cross:
        # 直接对原和（从 n 开始）定点向下累加；每个尾项都估计，非求近似后取余
        D=1<<(m.bit_length()+80)
        j=n; A=fac(n); lo=0
        while A<=D:
            lo+=D//(A-1)
            j+=1; A*=j
        # A>D，剩余整个尾和 < 3/D
        hi=lo+(j-n)+3
        ell=(m*lo-z*D)*(a-1)-v*D
        u=(m*hi-z*D)*(a-1)-v*D
        assert 0<ell<=u and (n-1)*u<4*D*(a-1)
        flag='ok'
    return i,good,v*10**9//(a-1),flag

def samples():
    for n in [5,8,10,20,30,50,80]:
        out=[]
        for shift in [0,1,2,((n+1)*(fac(n+1)-1)).bit_length()]:
            i,h,v,c=test(n,1<<shift)
            out.append((shift,i,h,v,c))
        print('n',n,'(shift,stop,event,scaled.floor,cross)',out,flush=True)
    for n in [5,7,8,9]:
        L=100000
        for stride in [1,grid(n)]:
            bins=[0]*10
            for k in range(1,L+1):
                _,v,a=forward(n,k*stride)
                bins[10*v//a]+=1
            print('n',n,'step',1 if stride==1 else 'W','bins',bins,flush=True)

if __name__=='__main__':
    if len(argv)>1:
        n=int(argv[1]); print('n',n,test(n),flush=True)
    else:
        check_inv()
        samples()
