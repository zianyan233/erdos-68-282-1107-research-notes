"""L: Euler 前缀的模素数带有理提升，精确高度、差分和跳量校验。"""
from math import factorial as f, comb, prod, log, gcd
from fractions import Fraction
from bisect import bisect_right

def primes(n):
    a = [1]*(n+1)
    for j in range(2, int(n**.5)+1):
        if a[j]:
            a[j*j::j] = [0]*((n-j*j)//j+1)
    return [j for j in range(2,n+1) if a[j]]

def best(P,u):
    # v ≡ a u (mod P), a>0. 连分数第二类最佳逼近，截到斜线 |v|=a。
    x,y=P,u%P
    a,b=0,1
    H=P+1
    while True:
        if max(y,abs(b))<H:
            H,A,V=max(y,abs(b)),abs(b),y if b>0 else -y
        if abs(b)>=y:break
        q,r=divmod(x,y)
        x,y,a,b=y,r,b,a-q*b
    assert A>=1 and not (A*u-V)%P and H==max(A,abs(V))
    return H,A,V

def test():
    for P in range(1,241):
        for u in range(P):
            H,a,v=best(P,u)
            assert min(max(t,min(t*u%P,-t*u%P)) for t in range(1,H+1))==H
    print('checked 28920 residue pairs by independent search')
    N=180;pr=primes(N)
    U=[0]*(2*N+1)
    V=[0]*(2*N+1)
    J=[0]*(2*N+1)
    for n in range(2,2*N+1):
        U[n]=n*U[n-1]+1
        assert U[n]==sum(f(n)//f(i) for i in range(2,n+1))
        V[n]=sum(f(n)//(f(i)**k) for i in range(2,n//2+1) for k in range(2,n//i+1))
        J[n]=sum(f(n)//(f(i)**(n//i)) for i in range(2,n+1) if n%i==0)
        assert U[n]+V[n]==n*(U[n-1]+V[n-1])+J[n]
    for n in range(2,N+1):
        r=n//5
        P=prod(p for p in pr if n+r<2*p<=2*n)
        assert V[n]%P==0 and all((J[j]-1)%P==0 for j in range(n,n+r+1))
        for d in range(0,min(n//2,20)+1):
            # 在仿射函数 r_n ↦ r_{n+j} 的两个自变量 0,1 上做整除核验。
            def R(j,t):return (t+U[n])*(f(n+j)//f(n))-U[n+j]
            def D(t):return sum((-1)**j*comb(d,j)*R(d+j,t) for j in range(d+1))
            for t in (0,1):
                assert D(t)==f(d)*sum((-1)**j*comb(d,j)*comb(n+j+d,d)*R(j,t) for j in range(d+1))
            assert abs(D(1)-D(0))<=2**d*f(n+2*d)//f(n)
    print('jump and affine checks ok up to n =',N)

def scan(limit=12000):
    pr=primes(limit); u=0; stats={};rows=0
    for n in range(2,limit+1):
        u=n*u+1
        if n>2400 and n%32 and n!=limit:continue
        r=n//(4*n.bit_length())
        P=prod(pr[bisect_right(pr,(n+r)//2):bisect_right(pr,n)])
        H,a,v=best(P,u)
        j=n.bit_length()
        row=stats.setdefault(j,[0,0,0,0,(1,None)])
        row[0]+=1;row[1]+=H<=n**2;row[2]+=H<=n**10;row[3]+=H**3<=2**n
        if P>1:row[4]=min(row[4],(log(H)/log(P),n))
        if n in (100,300,1000,2000,4000,8000,12000):
            print('sample n',n,'r',r,'bitlength(P,H)',P.bit_length(),H.bit_length(),'log(H)/n',round(log(H)/n,5))
        rows+=1
    print('dyadic start; sample count; H<=n^2; H<=n^10; H<=2^(n/3); min(log H/log P),arg')
    for j,row in sorted(stats.items()):
        print(2**(j-1),*row[:4],round(row[4][0],4),row[4][1])
    print('total',rows,'all n<=2400, then step 32')
if __name__=='__main__':
    test();scan()
