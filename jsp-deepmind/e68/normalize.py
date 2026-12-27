"""Q1–Q5 局部精确检验。只用整数、Fraction；不声称数值例子证明渐近引理。"""
from fractions import Fraction as F
from math import factorial as fac, comb, lcm, prod, gcd

def diff(k,d,n,w):
    return sum((-1)**i*comb(d,i)*w(k,n+i) for i in range(d+1))

def test_diff():
    def A(k,n): return fac(n)**k
    def Y(k,n): return sum((fac(n)//fac(j))**k for j in range(n+1))
    count=units=tight=fail=0
    for k in range(1,10):
        I=sum(F(1,fac(i)**k) for i in range(76))
        for d in range(0,21):
            if d%k==0:
                j=d//k
                assert abs(diff(k,d,0,lambda k,n:(fac(j)*comb(n,j))**k))==fac(d)
                tight+=1
            for n in range(0,20):
                a=diff(k,d,n,A);y=diff(k,d,n,Y)
                assert not y%fac(d)
                units+=gcd(y//fac(d),d+1)==1
                fail+=bool(y%fac(d+1))
                G=gcd(fac(d),fac(n)**k)
                assert not a%G
                e=a//G*I-y//G
                u=2*F(abs(a//G),fac(76)**k)
                assert 0<e-u<=e+u<=F(2,G*(n+1)**k)
                count+=1
    print('Q1,Q2: exact enclosures',count,'(d+1)! fails',fail,'relatively prime residual',units,'optimal on a summand',tight)

def trim(p):
    while p and not p[-1]:p.pop()
    return p

def add(p,q,c=1):
    r=p+[0]*max(0,len(q)-len(p))
    for i,x in enumerate(q):r[i]+=x*c
    return trim(r)

def mul(p,q):
    r=[0]*(len(p)+len(q))
    for i,x in enumerate(p):
        for j,y in enumerate(q):r[i+j]+=x*y
    return trim(r)

def pw(p,t):
    q=[1]
    for i in range(t):q=mul(q,p)
    return q

def z(p,n):
    return p[n] if 0<=n<len(p) else 0

def deriv(p):
    return [i*p[i] for i in range(1,len(p))]

def jet(p,s,j):
    return sum(comb(n,j)*x*s**(n-j) for n,x in enumerate(p) if n>=j)

def null(A):
    a=[list(map(F,row)) for row in A]
    r=0;cols=[]
    for c in range(len(a[0])):
        ip=next((i for i in range(r,len(a)) if a[i][c]),None)
        if ip is None:continue
        a[r],a[ip]=a[ip],a[r]
        a[r]=[x/a[r][c] for x in a[r]]
        for i in range(len(a)):
            if i!=r and a[i][c]:
                a[i]=[x-a[i][c]*y for x,y in zip(a[i],a[r])]
        cols.append(c);r+=1
    c=next(i for i in range(len(a[0])) if i not in cols)
    u=[F(i==c) for i in range(len(a[0]))]
    for i,j in enumerate(cols):u[j]=-a[i][c]
    den=lcm(*(x.denominator for x in u))
    return [int(x*den) for x in u]

def uv(h):
    u=v=[1]
    for j in range(h):
        u=mul(u,[-j,1]);v=mul(v,[j+1,1])
    return u,v

def test_wron():
    jets=ranks=deep=0
    for h in range(1,5):
        U,V=uv(h)
        for t in (10,17,26):
            d=t*2//5
            ut=pw(U,t);vt=pw(V,t)
            panel=[[z(ut,r-i) for i in range(d+1)]+[-z(vt,r-i) for i in range(d+1)]
                   for r in range(t*h-d,t*h+d+1)]
            w=null(panel)
            Q=w[:d+1];P=w[d+1:]
            A=mul(ut,Q);B=mul(vt,P);E=add(A,B,-1)
            assert 0<len(E)<=t*h-d
            W=add(mul(A,deriv(B)),mul(B,deriv(A)),-1)
            assert 0<len(W)<=2*h*t
            for s in (-h-2,h+1,19,67):
                u=jet(U,s,0);v=jet(V,s,0)
                assert u*v
                for l in (0,1,2):
                    R=pw([-s,1],l)
                    C=mul(A,R);G=mul(B,R)
                    J=2*h+(d+l)-(d-l)
                    vec=[]
                    for j in range(J+1):
                        a=jet(C,s,j);b=jet(G,s,j)
                        assert not a%u**max(0,t-j) and not b%v**max(0,t-j)
                        vec.append((a,b));jets+=1
                    r=next(i for i,x in enumerate(vec) if x!=(0,0))
                    if l:assert r>=l
                    assert any(x*vec[r][1]!=y*vec[r][0] for x,y in vec)
                    ranks+=1;deep=max(deep,r)
    print('Q4: jet divisibility',jets,'independent pairs',ranks,'max first nonzero index',deep)

def phases():
    ns=0
    for m,s,k in ((327,339,141),(339,352,146),(437,452,190)):
        X=prod(fac(i)-1 for i in range(2,m+1))
        assert X<fac(m+1)**(m+1)
        a=[]
        for j in (-1,0,1):
            n=s+2*j;t=k-j
            x=F(X,fac(n)**t)
            # 用短整数幂夹在开区间内部，避免 100 次大数幂
            assert n**((t+24)//25)<x**4<n**(4*t//25)
            a.append(x)
            assert fac(n+1)**(t-1)*fac(m)>2*X
            ns+=1
        b=s*(s-1);c=(s+1)*(s+2)
        assert a[0]*a[2]==a[1]*a[1]*b*c*F(b,c)**k
        print('Q5: phase',m,s,k,'X bits',X.bit_length())
    print('strict interior phases',ns)

if __name__=='__main__':
    test_diff()
    test_wron()
    phases()
