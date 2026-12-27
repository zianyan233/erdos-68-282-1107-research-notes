"""全秩、缺一秩矩阵的 Fraction 独立复算。S 用两个形式参数值代入，不假定 S 有理。"""
from fractions import Fraction as F
from math import factorial,gcd,prod,log10
def det(A):
    A=[x[:] for x in A]
    p=F(1)
    for j in range(len(A)):
        if not A[j][j]:
            for l in range(j+1,len(A)):
                if A[l][j]:
                    A[j],A[l]=A[l],A[j];p=-p;break
            else:return F(0)
        t=A[j][j];p*=t
        for i in range(j+1,len(A)):
            y=A[i][j]/t
            if y:
                for k in range(j+1,len(A)): A[i][k]-=y*A[j][k]
    return p
def data(l):
    J=range(2,l+1); A={n:factorial(n) for n in J}
    H=sum(F(1,A[n]-1) for n in J)
    c=F(1)
    for n in J:
        c*=(-1)**(n*(n-1)//2)*F(A[n]-1,A[n]**(n+1))
        for i in range(2,n):
            g=gcd(i,n)
            c*=(F(1,A[i])**(n//g)-F(1,A[n])**(i//g))**(2*g)
    return sum(J),H,c,A
def hankel(l,r,z,s=0):
    M,H,c,A=data(l)
    u=[z-sum((1-F(1,A[n])**(m//n))/(A[n]-1) for n in A) for m in range(2*r-1+s)]
    return det([u[s+i:s+i+r] for i in range(r)])
def lg(x):
    return round(log10(abs(x.numerator))-log10(x.denominator),3)
def check(l):
    M,H,c,A=data(l)
    for z in [F(0),F(1),H]:
        for s in [0,1]:
            zz=hankel(l,M+1,z,s)
            assert zz==c*(z-H)*prod(F((-1)**(n+1),A[n]) for n in A)**s
    T0=hankel(l,M,H);T1=hankel(l,M,H+1)-T0
    T1b=hankel(l,M,F(0))
    assert T1b==T0-H*T1
    if T1:
        off=-T0/T1
        print('L M log|C| sign(off) log|off| log(1/d_next) log den(H+off)',
           l,M,lg(c),1 if off>0 else -1,lg(off),lg(F(1,factorial(l+1)-1)),lg(F((H+off).denominator)))
    else:print(l,M,'zero slope')
if __name__=='__main__':
    for l in range(2,9):check(l)
