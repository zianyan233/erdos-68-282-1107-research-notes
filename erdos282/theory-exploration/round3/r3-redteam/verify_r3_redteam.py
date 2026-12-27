# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""[EXACT COMPUTATION] Independent finite controls; no project modules or data."""
import sys
sys.dont_write_bytecode = True
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, gcd, isqrt, lcm, prod

if not __debug__:
    raise RuntimeError("assertions required")


def val(x, p):
    assert x
    j = 0
    while x % p == 0:
        x //= p
        j += 1
    return j


def mod(x, m):
    return x.numerator * pow(x.denominator, -1, m) % m


def crt(*pairs):
    a, m = 0, 1
    for b, n in pairs:
        a += m * ((b-a)*pow(m, -1, n) % n)
        m *= n
    return a


def strip(a, b):
    while (g := gcd(a, b)) > 1:
        a //= g
    return a


def odd(a, b, limit):
    rows = []
    for i in range(limit):
        assert gcd(a, b) == 1 and b % 2 and b > 2*a
        if a == 1:
            break
        n = 1 + 2*((b+a-1)//(2*a))
        d = a*n-b
        g = gcd(d, b*n)
        assert 0 < d < 2*a and g == gcd(d, b*b)
        assert F(b*n, d) > F(b*b, 2*a*a)
        rows.append((a,b,n,d,g))
        a,b = d//g,b*n//g
    return rows, a, b


def clocks(rows):
    overlaps = edges = 0
    for u, (a,B,*_) in enumerate(rows):
        U,A,G,J = [1],[a],1,1
        for j,(h,b,n,d,g) in enumerate(rows[u:]):
            overlaps += gcd(B,G,n,A[-1]) > 1
            A.append(A[-1]*n-B*U[-1])
            U.append(U[-1]*n)
            G *= g
            J *= d
            assert A[-1] == G*(d//g) < a*2**(j+1)
            assert gcd(B,U[-1]) == gcd(B,G)
            assert gcd(B*B,J) == gcd(B*B,G)
            assert G % (B//gcd(B,b*n//g))**2 == 0
            D = strip(B,G)
            for k in range(j):
                edges += 1
                R = rows[u+k:u+j]
                h0,_,n0,d0,_ = R[0]
                S = sum(F(r[0],r[3]) for r in R)
                Q = lcm(*A[k+1:j+1])
                V = U[j]//U[k]
                T = A[k]*A[j]
                W = U[k]**2 * sum(V//r[2] for r in R)
                assert T*(n-n0) == A[k]*A[j+1]-A[j]*A[k+1]+B*B*W
                assert (Q*S).denominator == 1
                assert (a*a*Q*W-T*int(Q*S)) % B == 0
                if (n-n0) % B**3 == 0 and B*B > 2*(a*2**(j+1))**2:
                    assert (h,d)==(h0,d0) and T*int(Q*S)%B == 0
                if D > 1:
                    L = lcm(*(r[3] for r in R))
                    assert mod(n-n0-F(d,h)+F(d0,h0)-F(B,a)**2*S,D**3)==0
                    same = (h,d)==(h0,d0)
                    if D > 2*max(h,h0)**2:
                        assert ((n-n0)%D==0)==same==((n-n0)%D**2==0)
                    if same:
                        assert ((n-n0)%D**3==0)==(int(L*S)%D==0)
    return edges,overlaps


def branch(p,K,leave):
    # Lift backwards, one digit at a time, starting with the desired output.
    base = {13:9,43:37}[p]
    out = {13:10,43:1}[p] if leave else base
    m = p
    for i in range(K):
        x = base
        for precision in range(1,i+2):
            q = p**precision
            good = []
            for b in range(x, p*q, q):
                y = F(b*(b+43),26)
                if p==13 and mod(y,13)!=(4 if i==0 and leave else 2):
                    continue
                f = y*(y+78)/129
                if mod(f,q)==out%q:
                    good.append(b)
            assert len(good)==1
            x, = good
        out,m = x,m*p
    return out,m


def index5(K):
    pairs = []
    for p in (13,43):
        x,m = branch(p,K,True)
        y,_ = branch(p,K,False)
        assert val(x-y,p)==K
        assert (y*y+86*y+3877) % (p**(K+(p==13)))==0
        pairs.append((x,m))
    b = crt((27,36),*pairs)
    assert (b*b+86*b+3877)%(13*559**K)==0
    # Retain observation precision while consuming the row divisors.
    M = 36*5*559**(K+1)*2**(K+1)*3**K
    x = b
    for j in range(K):
        assert x%36==27 and x%43==37 and (x+43)%52==26
        y = x*((x+43)//26)
        assert y%13==(4 if j==K-1 else 2) and y%43==8
        assert (y+78)%86==43 and val(y+78,3)==1
        M //= 26*129
        x = y*((y+78)//129)%M
    assert x%13==10 and x%43==1 and x%36==27 and (x+3)%52==26
    if K>=2:
        assert x%5==0 and 13*(x+43)%5==4 and (x+43)%5==3
    if K<=3:
        rows,a,_ = odd(26,b,2*K+2)
        assert [r[3] for r in rows]==[43,78]*K+[3] and a==1
        z = F(b)
        private = b
        for i in range(2*K+5):
            h,d,g,c = (26,43,1,13) if i%2==0 else (43,78,3,43)
            B,E = z.numerator,z.denominator
            q = (z+d)/h
            N = q.numerator
            assert gcd(B*N,559)==1 and private==B
            assert gcd(h*N-B,B*N)==g and gcd(N//g,B)==1 and N%g==0
            private *= N//g
            z = z*q/g
            if i>=2*K:
                assert q.denominator==c*E and z.denominator==c*E*E
                assert h*N==c*(B+d*E) and B<2*N<4*B
            else:
                assert N==rows[i][2]
        for j in range(K-1):
            for r in range(1,K-j):
                L = K-1-j-r
                if L:
                    X = rows[2*j][1]
                    assert gcd(X**2//3,559)==1
                    assert (rows[2*(j+r)][1]-X)%(X*X//3*13*559**L)==0
    return b


def audit_o():
    fixtures = [(2,15),(14,183),(395,3719),(157,1137),(3751,71289),(19636,373095)]
    counts = []
    for a,b in fixtures:
        rows,h,_ = odd(a,b,14)
        assert h==1
        counts.append(clocks(rows))
        M = 2*prod(r[0]*r[4] for r in rows)*h
        twin = odd(a,b+17*M,len(rows))[0]
        for t,v in zip(rows,twin,strict=True):
            assert t[::3]==v[::3] and t[4]==v[4]
            assert all((x-y)%17==0 for x,y in zip(t,v))
    assert tuple(map(sum,zip(*counts)))==(578,75)
    # Reconcile two different turning lengths with the same six exterior tags.
    tags=((47,53),(61,67),(59,83),(101,137),(89,107),(197,251))
    extra=[]
    for j,pair in enumerate(tags):
        for p in pair:
            choices=[]
            for x in range(1,p):
                b=x
                for k in range(j+1):
                    a,d,g=(26,43,1) if k%2==0 else (43,78,3)
                    n=(b+d)*pow(a,-1,p)%p
                    if not n:
                        if k==j:
                            choices.append(x)
                        break
                    b=b*n*pow(g,-1,p)%p
            assert choices
            extra.append((choices[0],p))
    for K in (3,10):
        b=crt((index5(K),36*559**(K+1)),*extra)
        prefix=odd(26,b,6)[0]
        assert len(prefix)==6
        for j,(_,x,n,d,g) in enumerate(prefix):
            assert x%tags[j][0] and x%tags[j][1] and n%prod(tags[j])==0 and g in (1,3)
    assert gcd(15**2,9)==9!=gcd(15**2,3)
    assert gcd(183**3,27)==27!=gcd(183**3,9)
    assert branch(13,1,False)==(113,169) and branch(13,1,True)==(100,169)
    assert branch(43,1,False)==(123,1849) and branch(43,1,True)==(1843,1849)
    assert [index5(k) for k in (1,2,3,9)]==[3855159,1113371775,1279823121495,105159082494399505107392401047]
    b = crt((index5(3),36*559**4),(5**60,5**61))
    rows = odd(26,b,6)[0]
    assert val(rows[2][2]-rows[0][2],5)==120
    for p,length in [(5,2),(11,4),(29,7),(41,9)]:
        S = set(range(p))
        for _ in range(length):
            assert len(S)>1
            Y = {x*(x+43)*pow(26,-1,p)%p for x in S}
            S = {y*(y+78)*pow(129,-1,p)%p for y in Y}
        assert S=={0}
    H=9*5*11*29*41
    assert [next(t for t in range(60) if 26*2**t>H*H*h*(1+(t%2==0))) for h in (3,H//3)]==[37,53]
    for p,start,res in [(11,4,3),(13,3,3),(19,12,4),(101,46,14)]:
        M = 2*factorial(p-1)
        x = crt((-1,M),(res,p))
        for a in range(2,p):
            assert (x+1)%M==0
            n = 1+(x+1)//a
            assert n%2 and gcd(a+1,x*n)==(p if a==p-1 else 1)
            assert (n%p==0)==(a in (start,p-1))
            if a==p-1:
                assert x*n%p**2==0
            M //= a
            x = (x*n)%(M*p)
    assert odd(2,15,1)==([(2,15,9,3,3)],1,45)
    # A high level cannot be tied in a capped positive row.
    for cap in range(2,32):
        for p in (3,5,7,11,13):
            for e,f in product(range(7),repeat=2):
                if p**f>2*cap and p**min(e,f)<2*cap:
                    assert e<f
    for u in (6,8,10,12):
        t=isqrt(2**u)
        assert (t*(2**(t+u)*2)**(t+3)*4**(2**u)<15**(2**u)) == (u>=8)
    for p in (11,47):
        D=53**512
        b=crt((-1,2*factorial(p-1)),(-3,p),(2*D-3,53*D))
        n=(b+3)//2
        assert n%p==0 and val(n,53)==512 and n**9<D**10
    print("O: (edges, simultaneous paid overlaps)",counts,"; K=1,2,3,9; births through 101")


def factors(x):
    out = {}
    p = 2
    while p*p<=x:
        if x%p==0:
            out[p] = val(x,p)
            x //= p**out[p]
        p = 3 if p==2 else p+2
    if x>1:
        out[x] = 1
    return out


def square(X,expected=None):
    R = len(X)
    N = X[-1]
    tails = [sum(F(1,x*x) for x in X[i:]) for i in range(R)]
    M,A = [],[]
    for i,(x,t) in enumerate(zip(X,tails)):
        assert F(1,x*x)<=t<F(1,(x-1)**2)
        m = expected[i] if expected else prod(p**((e+1)//2) for p,e in factors(t.denominator).items())
        a = t*m*m
        assert a.denominator==1 and all(e<2 for e in factors(gcd(m*m,int(a))).values())
        M.append(m)
        A.append(int(a))
    L = lcm(*X[:-1])
    T = gcd(L,N)
    a = N//T
    D,b = 1,[]
    for i,m in enumerate(M):
        assert m%a==0 and L%(m//a)==0
        c = m//a
        H = (tails[i]-F(1,N*N))*c*c
        J = F(c,T)**2
        d = H.denominator
        assert d==J.denominator and H*a*a+J==A[i]
        assert (H.numerator*a*a+int(d*J))%d==0
        D = lcm(D,d)
        if i<R-1:
            assert (m*X[i])%M[i+1]==0
            b.append(m*X[i]//M[i+1])
    assert D==(N//gcd(*M))**2 and gcd(D,a)==1
    for i in range(R-2):
        assert A[i]*X[i]**4-b[i]**2*A[i+1]*(X[i]**2+X[i+1]**2)+(b[i]*b[i+1])**2*A[i+2]==0
    return M,D


def marks(X,M):
    N=X[-1]
    tests=0
    for mask in range(1<<(len(X)-1)):
        I=[i for i in range(len(X)-1) if mask>>i&1]
        L=lcm(*(X[i] for i in I))
        G=prod(a//gcd(a,b) for a,b in zip(M,M[1:]))
        assert all(G*N%x==0 for x in X[:-1])
        for p,e in factors(N).items():
            for j,m0 in enumerate(M):
                m = val(m0,p)
                if e<=m or any(val(X[i],p)>m for i in range(j,len(X)-1) if i not in I):
                    continue
                S=sum(F(1,X[i]**2) for i in I if i>=j)
                assert L%p**e==0 and val(S.numerator,p)-val(S.denominator,p)==-2*e
                assert mod(N*N*S+1,p**(2*(e-m)))==0
                tests+=1
    return tests


def audit_s():
    X=[65,565,65*1282]
    M,D=square(X)
    assert M==[5*113*1282,13*113*1282,X[-1]] and D==4225
    assert (X[-1]//gcd(M[0],M[-1]))**2==169
    tests=marks(X,M)
    # Two higher frozen 5-orders cancel to leave exactly the terminal order.
    for t in range(101,10000):
        if t%5 and (t*t+1)%25==0 and (t*t+1+25*t*t)%125==0:
            break
    X=[25,25*t]
    cancel=t
    # Choose terminal cofactor to cancel the remaining principal part.
    z=next(z for z in range(10**6,10**6+25) if z%5 and ((t*t+1)//25*z*z+t*t)%25==0)
    X.append(5*z)
    M,_=square(X)
    assert M[0]%5 and (t*t+1)%125 and val(t*t+1,5)==2
    tests+=marks(X,M)
    w,y,c,z0=45480882,65711170,2510153,54837458
    B,n=c+z0,w+y+z0
    assert 3*w==2*(c+y) and 4*w>3*B and 3*(c+y)<2*n
    assert min(2*(B-w)+2*(w+z0-y),c+2*(w+z0-y))>=B
    margins=[]
    for s in (F(1,2),F(17,32)):
        for k in range(38):
            h=s+(1-s)*2**k
            W,V,K,N=(h*t/B for t in (w,y,c,n))
            U=h-1-K
            assert K+V>h and N-2*W>h and N>h
            if not k:
                continue
            assert (h-s)/2>K and V>4*K and h-W<h/4
            assert 3*(h-s)/2<2*W and 3*W==2*(K+V) and 3*(K+V)<2*N
            assert N==1+U+W+V and N>3 and (W+V)/2-2*K>1 and 1+V<2*(U+W)
            assert (W>2)==(k>=3)
            if k==1:
                margins.append(((W+V)/2-2*K-1,2*(U+W)-1-V))
    # Independent literal skeleton; unit roots of -1 are supplied by the norms.
    K,Z=5,13**4
    i=next(x for x in range(2,25,5) if (x*x+1)%25==0)
    m=next(x for x in range(2000000,2001000) if x%26==0 and (x*x+1-i*Z)%25==0)
    V=m*m+1
    assert (V*V+Z*Z)%25==0
    l=next(x for x in range(13000,26000,130) if gcd(x*x+1,V)==1)
    W=l*l+1
    T=Z*W*V
    assert gcd(T,K)==1 and gcd(Z*W,V)==1
    assert W**3*2<(K*V)**2
    lock=[]
    for t,r,x in [(Z,5,K*Z),(W,l,W),(V,m,K*V)]:
        # Newton lift from mod t to mod t^2, including composite t.
        for _ in range(3):
            r=(r-(r*r+1)*pow(2*r,-1,t*t))%(t*t)
        assert (r*r+1)%(t*t)==0
        lock.append((r*(x//t)*pow(T//t,-1,t*t),t*t))
    a=crt(*lock)+T*T
    if not a%5:
        a+=T*T
    X=[K*Z,W,K*V,a*T]
    M,D=square(X,[a,a*K*Z,a*K*Z*W,a*T])
    assert D==T*T
    E=Z*W
    H=E**2*(F(1,(K*Z)**2)+F(1,W**2))
    assert mod(H*(a*V)**2+1,E*E)==0
    assert all(mod(H*(j*V)**2+1,E*E)!=0 for j in range(1,101))
    for j in (1,100):
        assert all(sum(F(1,v*v) for v in X[h:-1])+F(1,(j*T)**2)<F(1,(x-1)**2) for h,x in enumerate(X[:-1]))
    primes=list(factors(V))
    count=sum(gcd((130*j)**2+1,V)==1 for j in range(100,200))
    main=100*prod(F(p-2,p) for p in primes)
    assert abs(count-main)<=3**len(primes)
    # Full two-prime lock count against its actual unit-root capacity.
    for Q in (1,2,4,8,15,20,65):
        q=Q**2
        for u in (1,7,11):
            if gcd(u,Q)==1:
                count=sum((x*x-u*u)%q==0 for x in range(1,2*q+6))
                assert count<=4*2**len(factors(Q))*(1+F(2*q+5,q))
    print("S: marks",tests,"; cancellation t",cancel,"; W,V",W,V,"; k=1 margins",margins)


A=(8,11,16,13,16,11,8,13)
PR=(2,11,13)


def local(x,p,stop):
    # Work with spare input digits; only decisions through 'stop' matter.
    M=p**(4*stop+8)
    for i in range(stop):
        a,c=A[i%8],A[(i+1)%8]
        t=p**val(a,p)
        if (a%p==0 and not x%p) or (x+c)%t:
            return False
        M//=t
        n=((x+c)//t)*pow(a//t,-1,M)%M
        if p==2 and not x*n%2:
            return False
        x=x*n%M
        if c%p==0 and not x%p:
            return False
    return True


def projections(p):
    m,S=1,[0]
    out=[]
    for N in range(1,4):
        if p==2:
            blocks=([(4,1)] if N==1 else [(2,8*N-7)])+[(3,8*N-5),(3,8*N-3),(2,8*N-1)]
        elif p==11:
            blocks=[(1,8*N-6),(1,8*N-2)]
        else:
            blocks=[(1,8*N-4),(1,8*N)]
        for width,stop in blocks:
            S=[b+m*k for b in S for k in range(p**width) if local(b+m*k,p,stop)]
            m*=p**width
        assert all(local(x,p,8*N) for x in S)
        assert len(S)=={2:16**N//2,11:8**N//2,13:4**N}[p]
        if out:
            m0,S0=out[-1]
            assert Counter(x%m0 for x in S)==Counter({a:{2:16,11:8,13:4}[p] for a in S0})
        out.append((m,S))
    return out


def field_packet(data,points):
    # Algebra only: frequency recursion versus geometric sums in the spatial domain.
    q=prod(m for m,S in data)
    p,g=1088868353,1083142133
    assert all(p%i for i in range(2,isqrt(p)+1))
    assert pow(g,q,p)==1 and all(pow(g,q//r,p)!=1 for r in PR)
    B=q//(8*24**2)
    assert B==18176
    cuts=[data[0][0]//4,data[1][0],data[2][0]]
    power=[pow(g,y,p) for y in points]
    power2=[pow(g,-x,p) for x in range(17,41)]
    def freq(sign):
        ans=[B*len(points)*24]*2
        blocks=[[pow(g,sign*(q//m)*pow(q//m,-1,m)*x,p) for x in S] for m,S in data]
        blocks.append([pow(u,sign,p) for u in power2])
        vals=[[1]*len(t) for t in blocks]
        for h in range(1,B):
            s=B-h
            for t,w in zip(blocks,vals):
                for i,u in enumerate(t):
                    w[i]=w[i]*u%p
                s=s*sum(w)%p
            ans[0]+=s
            if all(h%c for c in cuts):
                ans[1]+=s
        return ans
    f1,f2=freq(1),freq(-1)
    scale=pow(24*B*B,-1,p)
    got=((f1[0]+f2[0]-B*len(points)*24)*scale%p,(f1[1]+f2[1]-2*B*len(points)*24)*scale%p)
    def geom(u,n):
        return n if u==1 else (pow(u,n,p)-1)*pow(u-1,-1,p)%p
    full=filtered=0
    for mask in range(8):
        c=prod(r for j,r in enumerate(cuts) if mask>>j&1)
        a,r=divmod(B,c)
        total=0
        for y in power:
            for x in power2:
                u=pow(x*y,c,p)
                inv=pow(u,-1,p)
                total+=(c-r)*geom(u,a)*geom(inv,a)+r*geom(u,a+1)*geom(inv,a+1)
        if not mask:
            full=total
        filtered+=(-1)**mask.bit_count()*total
    assert got==(full*scale%p,filtered*scale%p)==(741282685,93221843)
    return got


def newton(a,b,L):
    rows,_,_=odd(a,b,L)
    assert len(rows)==L
    h0,b0=a,b
    poly=[1]
    U=1
    for i,(h,x,n,d,g) in enumerate(rows,1):
        r=(n+1)//2
        poly=[r*j+k for j,k in zip(poly+[0],[0]+poly)]
        U*=g
        lhs=sum(v*F(-1,2)**k*(h0+b0*k) for k,v in enumerate(poly))
        assert 2**i*lhs==(d//g)*U
        assert prod(r[2] for r in rows[:i])*F(d,x*n)==F((d//g)*U,b0)
        assert max(k-val(h0+b0*k,2) for k in range(i+1))>=i-1
    return 2**L*lhs


def inverse3(y,bit,M):
    t=bit
    u=3
    while u<M:
        t=next(z for z in (t,t+u,t+2*u) if (z*(z-1)-3*y)%(3*u)==0)
        u*=3
    return t


def gap_hist(g):
    H=Counter()
    M=3**6
    for letters in product((0,1),repeat=g+1):
        y=0
        slope=1
        for j in range(g,0,-1):
            t=inverse3(y,letters[j],M)
            slope=slope*pow(2*t-1,-1,M)%M
            y=(3 if j%2 else 1)*t%M
        t=inverse3(y,letters[0],M)
        der=(1+pow(2*t-1,-1,M))*slope+9
        H[min(6,val(der,3))]+=1
    return dict(H)


def audit_p():
    sets=[projections(p) for p in PR]
    assert F(11,336)*F(221,1243)*F(4,11)==F(221,104412)
    assert prod(a**(2**(7-j)) for j,a in enumerate(A))==2**550*11**68*13**17
    assert not local(-3,11,2) and not local(13,13,4)
    assert [x for x in range(-18,17) if x%16==13]==[-3,13]
    assert (-19)*(-19+11)==19*8
    for j in range(3):
        for i in range(j):
            for mask in range(1,8):
                mass=F(1)
                for h,p in enumerate(PR):
                    if mask>>h&1:
                        m,S=sets[h][j]
                        t,Y=sets[h][i]
                        C=Counter(x%t for x in S)
                        assert set(C)==set(Y) and len(set(C.values()))==1
                        mass*=F(max(C.values()),m//t)
                assert mass==prod(r**(j-i) for h,r in enumerate((F(1,64),F(8,121),F(4,169))) if mask>>h&1)
                assert mass<=F(8,121)**(j-i)
    for j in (0,1):
        data=[s[j] for s in sets]
        q=prod(m for m,S in data)
        components=[[q//m*pow(q//m,-1,m)*x%q for x in S] for m,S in data]
        P=[(sum(t)+q//2-1)%q-q//2+1 for t in product(*components)]
        assert (min(x for x in P if x>0),max(x for x in P if x<0))==[(121229,-94499),(24292165005,-37961299235)][j]
        images={x*(x+11)//8 for x in P}
        assert len(images)==len(P) and min(images)>16 and all(x%16==13 for x in P)
        if not j:
            packet=field_packet(data,P)
        else:
            for b in sorted(P,key=abs)[:32]:
                x=b
                for i in range(8):
                    a,c=A[i],A[(i+1)%8]
                    assert (x+c)%(2*a)==a and gcd(x,2*a)==1
                    x=x*((x+c)//a)
                    assert x>16 and gcd(x,2*c)==1
                assert all(x%m in S for m,S in (s[0] for s in sets))
    assert newton(8,24292165005,12)==16 and newton(26,2531,2)==78
    assert odd(100,201,1)[0][0][2]==3
    for z in range(-32,33):
        x=1+2*z
        assert x*(x+8)==9+4*(5*z+z*z)
        y=F(z*(z+13),8)
        assert y*(y+8)/13==F(z*(z+13)*(z*(z+13)+64),8**2*13)
    assert gcd(8**2*13,11)==1
    for k in range(1,8):
        M=3**(k+1)
        roots=[0]
        for _ in range(k):
            roots=[inverse3(y,b,M) for y in roots for b in (0,1)]
        assert len(set(roots))==2**k
        for x in roots:
            for j in range(k):
                assert x*(x-1)%3==0
                x=x*(x-1)//3 % (M//3**(j+1))
            assert not x
    hist=[gap_hist(k) for k in (2,5,9)]
    assert hist==[{0:4,2:3,3:1},{0:32,2:24,3:6,4:2},{0:512,2:384,3:80,4:36,5:10,6:2}],hist
    print("P: 21 projection products; folds",len(P),"; packet",packet,"; graph",hist[-1])


def center(x,m):
    return (x+m//2)%m-m//2


def band(x,mods):
    return sum(F(abs(center(x,m)),m) for m in mods)/len(mods)


def cube():
    # Independent fair truth tables, including an unbounded-order analogue.
    def f(z):
        a,b,c,d,e,h=z
        return 41+700*d+400*b*e-8000*a*b*c+13*c*e*h
    Z=list(product((0,1),repeat=6))
    P=list(map(f,Z))
    mods=[n*n for n in range(17,33)]
    assert band(-8000,mods)>F(1,16)
    checked=0
    for degree in (3,2,1):
        faces={}
        for S in combinations(range(6),degree):
            out={}
            for z,v in zip(Z,P):
                key=tuple(z[i] for i in range(6) if i not in S)
                out[key]=out.get(key,0)+v*(-1)**sum(1-z[i] for i in S)
            assert len(set(out.values()))==1
            a=next(iter(out.values()))
            faces[S]=a
            for m in mods:
                assert 64*abs(center(a,m))<=2**degree*sum(abs(center(v,m)) for v in P)
                checked+=1
        P=[v-sum(a for S,a in faces.items() if all(z[i] for i in S)) for z,v in zip(Z,P)]
    assert len(set(P))==1
    # At every splice length both marginals have exactly the original table.
    Z=list(product((0,1),repeat=5))
    def g(z):
        return 33+5000*prod(z)+12000*z[0]*z[2]-7000*z[4]
    costs={v:band(v,mods) for v in map(g,Z)}
    pairs=Counter()
    for k in range(6):
        pairs=Counter((g(x),g(y[:k]+x[k:])) for x in Z for y in Z)
        assert Counter(v for (u,v),n in pairs.items() for _ in range(n))==Counter(g(z) for z in Z for _ in Z)
        lhs=sum(n*band(u-v,mods) for (u,v),n in pairs.items())
        rhs=2*len(Z)*sum(costs[g(z)] for z in Z)
        assert lhs<=rhs
        assert sum(n for (u,v),n in pairs.items() if 16**3<=abs(u-v)<16**4)<=16*lhs
    return checked


def factorial_controls():
    weights=[factorial(i)**2 for i in range(2,10)]
    law=Counter()
    last=Counter()
    for x in product((0,1),repeat=9):
        pr=prod(F(1 if v else i,i+1) for i,v in enumerate(x,2))
        Y=[i for i in range(2,10) if x[i-2]*x[i-1]]
        T=sum(weights[i-2] for i in Y)
        J=max(Y,default=0)
        if J:
            assert weights[J-2]<=T<2*weights[J-2]
        law[T]+=pr
        last[J]+=pr
    assert sum(law.values())==1 and len(law)==114
    for i in range(2,10):
        q=F(1,(i+1)*(i+2))
        assert q/4<=last[i]<=q
    P=Counter(factorial(16)**2*a*b+factorial(256)**2*b*c for a,b,c in product((0,1),repeat=3))
    assert sorted(P.values())==[1,1,1,5]
    for k in range(2,23):
        for n in range(1,22):
            m=(k*n)**2
            for t in P:
                if (center(t,n*n)-t)%k:
                    assert 2*abs(center(t,m))>=n*n
    for d in range(1,5):
        b=factorial(16)**d
        assert b%4==0
        for n in range(17,81):
            for p in (F(1,3),F(1,4)):
                assert (1-p)*abs(center(4,n**d))+p*abs(center(b+4,n**d))<=4+p*n**d/2
    return len(law)


def anchors():
    # Signed radix amplification for d! times the sample, and odd d=1.
    for d in range(1,6):
        for X in (2,3):
            L=factorial(X**d+d)**(4*d)
            for t in range(X**d):
                s=0
                for j in range(d):
                    c=(-1)**(d-1-j)*comb(d-1,j)
                    s+=c*((t+j)**d-j**d)
                    for y in (t+j,j):
                        if y:
                            assert L%(y*X**(4*d-1))==0
                assert s==factorial(d)*t
    for X in (3,5,7):
        L=strip(factorial(X),2)**4
        for t in range(1,X):
            pieces=(t,) if t%2 else (1,t-1)
            assert sum(pieces)==t and all(L%(u*X**3)==0 for u in pieces)
    for M in range(2,70):
        for t in range(M):
            for K in (1,2,5,13,33):
                assert 16*sum(abs(center(t*j,M)) for j in range(1,K+1))>=K*min(M,K*abs(center(t,M)))


def audit_g():
    minima=[]
    for d,N in ((1,32),(2,8),(2,16),(3,8)):
        mods=[i**d for i in range(N+1,2*N+1)]
        L=lcm(*mods)
        weights=[L//m for m in mods]
        hits=N
        mean=L*N
        for t in range(N**(d+1),N**(d+2)):
            a=[abs(center(t,m)) for m in mods]
            hits=min(hits,sum(32*x>=m for x,m in zip(a,mods)))
            mean=min(mean,sum(x*w for x,w in zip(a,weights)))
        assert 16*mean>L*N and band(L,mods)==0
        minima.append(hits)
    assert minima==[20,4,11,5]
    for d,a,b,c,e,u,I,hits in [(1,2,9,716690,3583449,631,range(179,357,2),84),
                                (2,34,225,27615034,248535225,1051,range(1308,2615),1228)]:
        D=a*e-b*c
        assert e==b*u*u and D>0 and D%(7*b*b)==0 and u%7==1
        assert sum(32*abs(center(D,n**d))>=n**d for n in I)==hits
        for t in (F(a,b),F(c,e)):
            root,prev=(5,3) if d==1 else (3,2)
            r=t-F(1,root**d)
            assert 0<r and t<F(1,prev**d)
            assert r.numerator==1 and (r.denominator%2 if d==1 else isqrt(r.denominator)**2==r.denominator)
    # Every integer in this sample interval is probed, and aliases still exist.
    hits=[sum(32*abs(center(a,n*n))>=n*n for n in range(2,18)) for a in range(1,4097)]
    assert min(hits)>0 and all(center(lcm(*range(2,18))**2,n*n)==0 for n in range(2,18))
    anchors()
    print("G: band minima",minima,"; face inequalities",cube(),"; dense outputs",factorial_controls(),"; anchors d=1..5")


if __name__=="__main__":
    audit_o()
    audit_s()
    audit_p()
    audit_g()
    print("[EXACT COMPUTATION] PASS")
