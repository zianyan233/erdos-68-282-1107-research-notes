"""AK. Exact arithmetic defensive checks. Never tests S's rationality."""
from fractions import Fraction as F
from math import factorial as f, comb as C, lcm
from itertools import accumulate
def D(x): return [j*a for j,a in enumerate(x)]
def z(x): return [0]+x[:-1]
def minus(x,y): return [a-b for a,b in zip(x,y)]
def comb(*args): return [sum(c*a for (c,_),a in zip(args,row))
                         for row in zip(*(v for c,v in args))]
def mul(x,y): return [sum(x[i]*y[k-i] for i in range(k+1))
                      for k in range(len(x))]
def shift(x,k,t): return [t*x[i+k] if i+k<len(x) else 0 for i in range(len(x))]
def chk(n,h,full):
    N=n+h; b=N+h; s=(-1)**h; A=f(n); d=f(n)//f(2*h)
    nu=(b+1)*C(b,h)*C(b,n); tau=f(b+1)//f(N)
    assert F(nu,d)==F(f(b)*f(b+1),A*A*f(h)*f(N))
    lim=2*b+15
    M=lim+N+h+4
    Y=[1]
    for i in range(1,M+1): Y.append(1+i*Y[-1])
    e=F(Y[M],f(M))
    rho=[e*f(i)-y for i,y in enumerate(Y)]
    def dd(x,k):
        return sum((-1)**i*C(k,i)*x[N+i] for i in range(k+1))
    pp=[]; qq=[]; KK=[]; phi=[]
    for j in (0,1):
        l=h+j
        P=(-1)**l*dd([f(i) for i in range(N+l+1)],l)//f(N)
        Q=(-1)**l*dd(Y,l)-P*Y[N]
        U=C(N,h)*P
        V,r=divmod((Y[N]-f(N)//A*Y[n])*P+Q,f(h)); assert r==0
        pp.append(U); qq.append(V); K=F(f(N)*P,f(b)); KK.append(K)
        assert d*tau*U==nu*K*A
        H=F(tau,f(h))*dd(rho,l)
        assert tau*(U*rho[n]-V)==(-1)**l*H
        phi.append(H)
    assert pp[0]*qq[1]-pp[1]*qq[0]==s*C(N,h)
    R=lambda j: sum(F(A,f(i))**j for i in range(n+1,M+1))
    c=(A-1)*sum(F(1,f(i)-1) for i in range(n+1,M+1))
    x=rho[n]-R(2)
    err=A*(rho[n]-c)-x
    assert 0<err<=F(4,A)
    for a,m in [(c.numerator,c.denominator),(n-3,2*n+1),(0,1)]:
        I=[U*a-V*m for U,V in zip(pp,qq)]
        J=[d*s*(-1)**j*phi[j]-nu*KK[j]*x for j in range(2)]
        assert I!=[0,0]
        assert I[1]*J[0]-I[0]*J[1]==d*tau*s*C(N,h)*(a-m*c-m*err/A)
    if not full: return
    # Check Kummer polynomials and their two distinct analytic/singular solutions.
    L=range(lim+1)
    P=[F((-1)**i*C(h,i)*f(b-i),f(b)) if i<=h else 0 for i in L]
    Q=[F(C(N,i)*f(b-i),f(b)) if i<=N else 0 for i in L]
    H=[F(C(h+i,i),C(b+1+i,i)*f(i)) for i in L]
    E=[F(A,f(n+i)) for i in L]
    B=[E[i//2]**2 if not i%2 else 0 for i in L]
    W=[(n+(i+1)//2)*E[(i+1)//2]**2 if i%2 else 0 for i in L]
    KJ=[P,D(P),H,D(H)]
    assert KK==[sum(P), b*sum(P)-sum(D(P))]
    # Truncating the Euler sum at M introduces h unmatched high coefficients;
    # the truncated residuals are enclosed, never substituted as exact infinite values.
    assert all(abs(phi[j]-sum(KJ[2+j])) <= F(10,f(lim-1)) for j in (0,1))
    assert D(D(P))==comb((h,z(P)),(b+1,D(P)),(-1,z(D(P))))
    assert D(D(H))==comb((h+1,z(H)),(-b-1,D(H)),(1,z(D(H))))
    Q1=minus(D(Q),z(Q))
    assert minus(D(Q1),z(Q1))==comb((h,z(Q)),(b+1,Q1),(-1,z(Q1)))
    wr=minus(mul(P,Q1),mul(D(P),Q))
    assert len([x for x in wr if x])==1 and wr[b+1]!=0
    assert D(E)[1:]==comb((1,z(E)),(-n,E))[1:]
    assert D(B)[1:]==comb((2,z(W)),(-2*n,B))[1:]
    assert D(W)==comb((2,z(B)),(-2*n-1,W))
    G=KJ+[mul(y,p) for y in (E,B,W) for p in KJ[:2]]
    den=1
    for j in range(1,lim+1):
        den=lcm(den,j)
        for i in range(10):
            y=G[i][j]*f(j)
            assert abs(y)<= (n+j+1)**3*4**j
        for i in (0,1):
            assert D(G[4+i])[j]==(mul(E,D(G[i]))[j]+G[4+i][j-1]-n*G[4+i][j]+n*G[i][j])
            assert D(G[6+i])[j]==(mul(B,D(G[i]))[j]+2*G[8+i][j-1]-2*n*G[6+i][j]+2*n*G[i][j])
            assert D(G[8+i])[j]==(mul(W,D(G[i]))[j]+2*G[6+i][j-1]-(2*n+1)*G[8+i][j])
    for j in range(lim+1,b+lim+2): den=lcm(den,j)
    assert all((x*f(j)*den**4).denominator==1 for col in G for j,x in enumerate(col))
if __name__=='__main__':
    a=b=0
    for n in range(2,44):
        for h in sorted({0,n//3,n//2}):
            full=n<=13 or (h==n//2 and n in (16,21,28))
            chk(n,h,full);a+=1;b+=full
    print('distinct (n,h):',a,'exact rows:',3*a,'full coefficient checks:',b)
    # h=floor(n/2): even if n odd, the factor b+1=2n cancels n.
    print('odd balance C integral for n=3..23:', all(((2*n)*C(2*n-1,n//2)*C(2*n-1,n))%n==0 for n in range(3,24,2)))
