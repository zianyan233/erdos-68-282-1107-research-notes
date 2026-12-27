"""AE，真实阶乘幂窗口和临界高度整反例；完全有理数。"""
from fractions import Fraction as F
from math import isqrt
from random import Random
from bins import tables
rng=Random(31868086)
def norm(x):return sum(map(abs,x))
def add(x,y,k=1):return [a+k*b for a,b in zip(x,y)]
def mul(x,y):
    return [sum(x[i]*y[t-i] for i in range(t+1)) for t in range(len(x))]
def put(f,B):
    r=[0]*len(f)
    for a in B[::-1]:
        r=mul(r,f); r[0]+=a
    return r
def check(D,f,B,J):
    N=len(f)-2;b=len(B)
    assert len(J)==b+1 and N>=b+1
    u,v=f[1:3];U=u*D;y=D*v/u
    assert U.denominator==1
    r=f[:-1];g=[0]+[D*t for t in f[2:]]
    rho=y*v-D*f[3]
    R=add(g,r,-y)
    assert R[:3]==[0,0,-rho]
    C=add(J,B+[0],-U)
    V=add(J,[0]+B,y)
    E=add(put(r,C),mul([U]+g[1:],put(r,B)))
    assert E==add(put(r,V),mul(R,put(r,B)))
    assert [0]+E==add(mul([D*t for t in f],put(f,B)),[0]+put(r,C))
    assert norm(r)<=1
    err=b*norm(r[2:])
    m=u**b-err
    assert (U-norm(g))*m*norm(B)<=norm(E)+norm(C)
    assert m*norm(V)<=norm(E)+norm(R)*norm(B)
    h=norm(V)<1 and any(B)
    if h:
        assert abs(rho)*u**b <=norm(E)+err*norm(V)+norm(R[3:])*norm(B)+abs(rho)*err*norm(B)
    if 2*norm(V)*norm(B)<1 and h:
        i=next(i for i,t in enumerate(B) if t)
        assert J==[-a*F(-J[i+1],B[i]) for a in [0]+B]
    return E,rho,V,m
def cases():
    count=small=positive=0
    for m,s in [(2,8),(3,12),(4,28),(6,40),(7,60),(9,92),(12,140)]:
        D,b=tables(m,s,7)
        f=[F(t,D**i) for i,t in enumerate(b)]
        y=D*f[2]/f[1]
        for n in (1,2,3,4,5):
            for j in range(8):
                B=[rng.randrange(-7,8) for _ in range(n)]
                if not any(B):B[-1]=1
                J=[0]+[-round(y*a) for a in B]
                if j==7:J[-1]+=3
                E,rho,V,mg=check(D,f,B,J)
                count+=1;small+=norm(V)<1;positive+=mg>0 and rho>0
    print("real finite bins",count,"height(V)<1",small,"positive margin and rho",positive)
def adversary():
    n=0
    for q in (2,3,11,105,10**6,10**12+11):
        for L in (2,3,11,200):
            M=q**4*L**2
            d=1+q*q*(M*M//(L*L));U=(q*M+1)**2-d;D=L*U
            assert U%(q*q)==0
            y=M+F(1,q);u=F(1,L)
            f=[F(0),u,u*y/D,F(U*d,q*q*D**3)]+[F(U*M**(t-1),D**t) for t in range(4,9)]
            assert all((t*D**i).denominator==1 for i,t in enumerate(f))
            B=[q,1];J=[0,-q*M-1,-M]
            E,rho,V,mg=check(D,f,B,J)
            assert J[1]*B[1]-J[2]*B[0]==-1
            assert V==[0,0,F(1,q)] and E[:3]==[0,0,0]
            assert rho==u*u/(q*q)
            if q>10:
                assert abs(norm(E)/rho/u-1)<F(1,10)
            n+=1
    print("nonfactor determinant -1, exact quadratic cancellation",n)
if __name__=='__main__':cases();adversary()
