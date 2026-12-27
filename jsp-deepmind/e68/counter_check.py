"""用分数上下界选取相邻区间严格重叠的分支；从不把浮点近似当成相等。"""
from math import factorial
from fractions import Fraction as F

def step(n):
    k=1
    while factorial(k+1)**(k+1)<=n:k+=1
    return factorial(k)
def rad(n):
    return F(step(n)*(n*n+1),factorial(n)**2)
def inc(n,j):
    a=factorial(n)-1
    return F(step(n)*j,a*(a-step(n)*j))
def record(m,L):
    cap=2*L+6
    a=[factorial(n) for n in range(cap+2)]
    h=F()
    for i in range(2,cap+1):
        h+=F(1,a[i]-1)
        if i==2*m:y=h+F(2,a[i+1])
    # 向外取整：L=150 时 2^(-2200) 远小于最后的 R_L。
    D=1<<max(2200,2*a[L].bit_length()+128)
    lower=F((D*(y-h-F(2,a[cap+1]))).__floor__(),D)
    upper=F((D*(y-h)).__floor__()+1,D)
    assert 0<lower<=upper<rad(m)
    initial_upper=upper
    out=[]
    for n in range(m,L):
        avail=lower
        lo,hi=0,n*n+2
        while lo+1<hi:
            j=(lo+hi)//2
            if inc(n,j)<=avail:lo=j
            else:hi=j
        assert lo<=n*n+1
        z=D*inc(n,lo)
        lower-=F(z.__ceil__(),D)
        upper-=F(z.__floor__(),D)
        assert 0<=lower<=upper<=rad(n+1)
        out.append(lo)
    assert upper<=initial_upper
    print('prefix through',m-1,'goal bits',y.numerator.bit_length(),y.denominator.bit_length(),
          'j[:9]',out[:9],'n checked through',L-1,'residual < 2^-',rad(L).denominator.bit_length()-rad(L).numerator.bit_length()-1)
if __name__=='__main__':
    for m in (12,28,50):record(m,150)
