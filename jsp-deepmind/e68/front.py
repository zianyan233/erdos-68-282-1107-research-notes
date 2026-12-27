"""R1,R2 多列有符号抵消，全部判定使用整数和 Fraction。"""
from normalize import F,fac,comb,prod,trim,add,mul,pw,z,jet,null
from itertools import permutations,combinations,product
from collections import defaultdict
from math import gcd
from random import Random

def determinant(M):
    n=len(M)
    if not n:return 1
    a=[row[:] for row in M];d=1;sgn=1
    for j in range(n-1):
        if not a[j][j]:
            i=next((i for i in range(j+1,n) if a[i][j]),None)
            if i==None:return 0
            a[i],a[j]=a[j],a[i];sgn=-sgn
        for i in range(j+1,n):
            for k in range(j+1,n):
                v=a[j][j]*a[i][k]-a[i][j]*a[j][k]
                if isinstance(v,int) and isinstance(d,int):
                    v,w=divmod(v,d)
                    assert not w
                else:v/=d
                a[i][k]=v
        d=a[j][j]
    return sgn*a[-1][-1]

def poly_front(j,r,h=1):
    p=[0]*(h*j)+[1]
    for m in range(j*h+1,h*(r-1)+1):p=mul(p,[m,1])
    return p

def pade():
    count=hits=nonzero=0;missing=[]
    for r in (3,4,5):
        m=r-1
        for t in (11,17,23,31,43):
            d=max(1,t//(r+1));H=(r-1)*d
            P=[pw(poly_front(i,r),t) for i in range(r)]
            M=[[z(p,l-j) for p in P for j in range(d+1)]
               for l in range(t*m-H,t*m+d+1)]
            u=null(M)
            A=[mul(p,u[j*(d+1):(j+1)*(d+1)]) for j,p in enumerate(P)]
            f=[]
            for a in A:f=add(f,a)
            assert 0<len(f)<=t*m-H
            if not all(A):
                missing.append((r,t,d,[len(x) for x in A]));continue
            for s in (-2*r,3,11,100,257):
                w=[jet(poly_front(j,r),s,0) for j in range(r)]
                assert all(w)
                C=[]
                for l in range(t):
                    row=[jet(a,s,l) for a in A]
                    assert all(not x%y**(t-l) for x,y in zip(row,w))
                    C.append(row)
                    if l+1>=r and any(determinant([C[j] for j in B]) for B in combinations(range(l+1),r)):break
                else:raise ValueError((r,t,s))
                assert l<=r+r*(r-1)*m
                nonzero=max(l,nonzero)
                count+=1
                v=[x**t for x in w]
                for coeff in product(range(-2,3),repeat=r):
                    if not any(coeff):continue
                    assert sum(b*c for b,c in zip(v,coeff))
                    hits+=1
    print('R1 finite sparse witnesses',missing)
    print('R1 independent jets',count,'max order',nonzero,'small signed vectors',hits)

def syl(a,b):
    d=len(a)-1
    M=[]
    for u in (a,b):
        for i in range(d):
            M.append([0]*i+list(u)+[0]*(d-1-i))
    return M

def formal(a,b):
    r=len(a);d=r-1
    M=syl(a,b)
    coeff=defaultdict(int)
    for p in permutations(range(2*d)):
        val=prod(M[i][k] for i,k in enumerate(p))
        if not val:continue
        sign=(-1)**sum(k>l for i,k in enumerate(p) for l in p[i+1:])
        mon=[0]*r
        for i,k in enumerate(p):mon[k-i%d]+=1
        coeff[tuple(mon)]+=sign*val
    return {m:v for m,v in coeff.items() if v}

def resultant():
    rng=Random(68)
    cnt=par=zero=0
    for r in range(3,6):
        for i in range(24 if r<5 else 6):
            a=[rng.randrange(-3,4) for _ in range(r)]
            b=[rng.randrange(-3,4) for _ in range(r)]
            a[0]=a[-1]=1
            if i%2==0:
                b[0]=b[-1]=2;b[1]=2*a[1]+1
            if all(b[0]*x==y for x,y in zip(a,b)):b[1]+=1
            par+=b[0]==b[-1]
            coeff=formal(a,b)
            assert coeff
            for h in (1,2):
                orders=set()
                for m in coeff:
                    assert sum(m)==2*(r-1)
                    orders.add(tuple(sum(m[:j+1]) for j in range(r-1) for _ in range(h)))
                assert len(orders)==len(coeff)
                for s,k in ((5,9),(14,3),(52,7)):
                    Y=[F(s**(j*h)*fac(s),fac(s+j*h))**k for j in range(r)]
                    det=determinant(syl([x*y for x,y in zip(a,Y)],[x*y for x,y in zip(b,Y)]))
                    assert det==sum(c*prod(y**e for y,e in zip(Y,m)) for m,c in coeff.items())
                    cnt+=1;zero+=not det
    print('R2 formal expansion, leading columns parallel',par,'exact calls',cnt,'vanishing at small point',zero)

def tail():
    cases=bad=0
    for n in range(3,24):
        for l in (2,7,n,n**2,3*n**2):
            a=fac(n)
            u=sum(F(a**l,fac(j)**(l-1)*(fac(j)-1)) for j in range(n,n+10))
            bound=F(2,(n+1)**l)+F(4,a)
            w=4*F(a,fac(n+10))**l
            assert 1<u and u+w<=1+bound
            bad+=(u-1)>F(1,n**(l//2))
            cases+=1
    print('R2 column warning',bad,'of',cases,'relative errors > n^(-floor(l/2))')

def triple():
    count=0
    for h in (1,2,4):
        for s,t,g in ((22,7,1),(46,19,1),(160,40,2),(251,241,1)):
            A=fac(s)
            u=A//fac(s-h);v=fac(s+h)//A
            X=A**t
            x,y,z1=[F(X,fac(s+h*j)**(t-j*g)) for j in (-1,0,1)]
            assert x*z1*v**t==(u*v)**g*u**t*y*y
            for a,b,c,d,e,f in product(range(-1,2),repeat=6):
                p=b*f-c*e;q=c*d-a*f;r=a*e-b*d
                E=max(abs(a*x+b*y+c*z1),abs(d*x+e*y+f*z1))
                assert abs(q*q*x*z1-p*r*y*y)<=4*E*(z1+y)
                count+=1
    print('R2 cross minors',count)

if __name__=='__main__':
    pade()
    resultant()
    tail()
    triple()
