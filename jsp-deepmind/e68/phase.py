"""Complete-layer lattice: all validation with enclosing rational intervals."""
from fractions import Fraction as F
from math import factorial as fac
from itertools import product
from random import Random

def interval(m,k,N,true):
    # truncate after N; next atoms bounded by a series of ratio <=1/(N+2)
    D=fac(N+1)
    a=sum(D//(fac(i)**(k-1)*(fac(i)-1) if true else fac(i)**k) for i in range(m+1,N+1))
    return F(a,D),F(a+N-m+4,D)

def near(x):
    return (2*x.numerator+x.denominator)//(2*x.denominator)

def cover(f,T,th,K,b,L):
    a=T
    u=[0]*len(f)
    for i in range(K-1,-1,-1):
        u[i]=near(a*f[i]-th[i])
        a=(th[i]+u[i])/f[i]
    return b+L*near((a-b)/L),u

def test():
    rand=Random(68)
    counts=[0,0]; ratios=[]; sample=[]
    for m in (2,3,4,5,7,10,15,22):
        A=fac(m+1); C=F(m+2,m+1)*F(A,A-1)
        for true in (False,True):
            K=9
            rs=[interval(m,i,14*(m+1),true) for i in range(1,K+2)]
            f=[(l+h)/2 for l,h in rs]
            for i,(l,h) in enumerate(rs):
                assert F(1,A**(i+1))<=l<h<=C/A**(i+1)
            for j in range(K+1):
                T=1/f[j-1] if j else F(1)
                t,u=cover(f,T,[F(0)]*len(f),max(0,j-1),0,1)
                if j: u[j-1]=1
                assert (t==1 if j==0 else t>0)
                e=max(max(abs(t*l-r),abs(t*h-r)) for (l,h),r in zip(rs,u))
                assert F(1,1+C*A)<=e<=C/F(A-1)
                counts[0]+=1;ratios.append((A*e,m,j))
                if j==4 and not true:
                    H=sum(F(1,fac(n)-1) for n in range(2,m+1))
                    sample.append((m,round(float(A*e),6), round(float(abs(t*H-near(t*H))),6)))
            for b,L in [(0,1),(3,8),(-11,33)]:
                for _ in range(5):
                    T=rand.randint(-A**K,A**K)
                    th=[F(rand.randrange(124),123) for j in range(K)]
                    t,u=cover(f,T,th,K,b,L)
                    r=F(L,2)
                    assert (t-b)%L==0
                    for (l,h),a,y in zip(rs,u,th):
                        assert max(abs(t*x-y-a) for x in (l,h))<=h*r+F(1,A**4)
                        r+=F(1,2*l)
                    assert abs(t-T)<=r+F(1,A**4)
                    counts[1]+=1
    print("unit triangular columns, simultaneous AP tests",counts)
    print("max A*e rounded",float(max(ratios)[0]),max(ratios)[1:])
    print("m, A*e (x column 4), norm(t H_m):",sample)
    # At radius 1/A, the first column for unrestricted t need not qualify:
    # f1 is strictly greater than 1/A.  Also determinant W of a sublattice
    # need not be spread; enumerate small instances to illustrate.
    for m in (2,3,4):
        A=fac(m+1)
        H=sum(F(1,fac(i)-1) for i in range(2,m+1))
        K=2
        ns=[interval(m,i,40,False)[0] for i in range(1,K+2)]
        for L in sorted({1,37,H.denominator}):
            D=fac(41)
            a,b,c=[int(x*D) for x in ns]
            def radius(t):
                x=t*a%D; y=t*b%D
                return max(min(x,D-x),min(y,D-y),t*c)
            v,t=min((radius(t),t) for t in range(L,(A**3)//2+L,L))
            v=F(v,D)
            print('A,L,argmin,scaled radius/truncated (K=2)', A,L,t,round(float(A*v),8))
if __name__=='__main__': test()
