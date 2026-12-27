"""互异集合分拆权的精确检验；所有比较使用整数。"""
from math import comb,factorial as fac,prod,isqrt
from fractions import Fraction as F

def T(m):return m*(m+1)//2-1
def peak(n):return (isqrt(8*(n+1)+1)-1)//2
def ratio(l):
    return sum(F(fac(h))*(F(1,h+2)+F(1,l+3))**h for h in range(2,l+1))+F(fac(l+1),(l+3)**(l+1))
def bound():
    L=11
    s=sum(F(fac(h))*(F(1,h+2)+F(1,L+3))**h for h in range(2,L+2))
    s+=5*F(fac(L+2)*2**(L+2),(L+4)**(L+2))
    ss=[ratio(l) for l in range(1,L)]
    assert s<F(6,7) and max(ss)<F(6,7)
    print('upper small',max(ss),'tail',s,flush=True)

def sets(n,lo=2):
    if n==0:
        yield ()
    for i in range(lo,n+1):
        for x in sets(n-i,i+1):
            yield (i,)+x
def lower(S):
    r=max(x for x in S if x>2 and x-1 not in S)
    return S.difference({r}).union({r-1}),r,r==max(S)
def rev(K,last):
    r=max(K)+1 if last else max(x for x in range(2,max(K)) if x not in K)
    assert r-1 in K
    return K.difference({r-1}).union({r})
def entries(n):
    sums=[0]*n
    count=0
    for X in sets(n):
        I=set(X)
        l=len(I);den=prod(fac(i) for i in I)
        sums[l]+=fac(n)//den
        if l>=peak(n)-1:continue
        count+=1
        h=min(x for x in range(2,l+2) if x not in I)
        K=I.union({h});hist=[];v=1
        for s in range(h):
            start=K
            K,r,last=lower(K)
            assert r>=h+2
            if last:assert r*r>=n and r>=l+3
            if h==l+1:assert last
            assert rev(K,last)==start
            hist.append(last);v*=r
        assert len(K)==l+1 and sum(K)==n and prod(fac(i) for i in K)*v==den*fac(h)
    return sums,count

def check(N):
    A=[[0]*(peak(n)+1) for n in range(N+1)]
    A[0][0]=1
    for i in range(2,N+1):
        c=1
        # C(n,i) iterative update
        c=comb(N,i)
        for n in range(N,i-1,-1):
            for j,x in enumerate(A[n-i]):
                if x:A[n][j+1]+=c*x
            c=c*(n-i)//n
    worst=(F(0),0,0)
    moves=0
    cross=[]
    for n in range(2,N+1):
        m=peak(n); k=m-1
        if n<=54:
            sums,cnt=entries(n)
            assert sums[:k+1]==A[n][:k+1]
            moves+=cnt
        for j in range(1,k):
            assert A[n][j+1] and 7*A[n][j]<=6*A[n][j+1]
            if A[n][j]*worst[0].denominator>A[n][j+1]*worst[0].numerator:
                worst=(F(A[n][j],A[n][j+1]),n,j)
        for p,q in [(1,0),(0,1),(3,4)]:
            c=sum((-1)**j*(p+j*q)*x for j,x in enumerate(A[n]))
            assert (-1)**k*c>0
        if n==T(m):
            B=prod(fac(i) for i in range(2,m+1))
            cross.append((m,float(F(A[n][k]*B,fac(n))),float(F((-1)**k*c*B,(3+4*k)*fac(n)))))
    print('N',N,'insert inverse',moves,'worst',worst, 'peaks',cross[-4:],flush=True)
if __name__=='__main__':
    bound();check(600)
