"""T3/T4: exact finite checks; exp/float is NOT used for decisions."""
from fractions import Fraction as F
from math import factorial as fac, gcd, comb, log
from itertools import count

def pair(m,h):
    P,Q,p,q = 1,0,m,1
    for l in range(1,h+1):
        P,Q,p,q = p,q,(m+l)*p+l*P,(m+l)*q+l*Q
    return P,Q,p,q

def shift(n,h):
    D,Z=1,0
    for j in range(n+1,n+h+1):
        D,Z=j*D,1+j*Z
    return D,Z

def bounds(n,t,orig):
    # Bound (n!-1) sum 1/(j!-1) or n! sum 1/j! in units 1/t!.
    A=fac(n); B=fac(t); den=A-int(orig)
    S=0; f=A
    for j in range(n+1,t+1):
        f*=j
        S+=B//(f-int(orig))
    # Beyond t the unscaled tail is < 2/(t!*t), so the error costs <=1 extra unit.
    return F(S*den,B), F((S+t-n+1)*den,B)

def rows(n,h):
    m=n+h
    D,Z=shift(n,h)
    P,Q,p,q=pair(m,h)
    H=fac(h); C=comb(m,h)
    assert D==C*H
    assert P*q-p*Q==(-1)**h*H
    a,b,c,d=C*P,(P*Z+Q)//H,C*p,(p*Z+q)//H
    assert H*b==P*Z+Q and H*d==p*Z+q
    assert P*d-p*b==(-1)**h and a*d-c*b==(-1)**h*C
    assert a*H*fac(n)<=fac(m+h) and c*H*fac(n)<=fac(m+h+1)
    return a,b,c,d

def inverse(V,D,a,b):
    r=V*pow(a+b,-1,D)%D
    return V-a*r

def transport(V,D,a,b):
    r=V*pow(b,-1,D)%D
    t=(V-b*r)//D
    return V+a*r,r,t

def test(N):
    fail_k=[]; fail_freeze=[]; detbad=[]; kmax=0; total=0
    H=F(0)
    for n in range(2,N+1):
        A=fac(n); D=A-1; H+=F(1,D)
        L=(D*H).denominator
        assert L==H.denominator//gcd(D,H.denominator)
        if n<3: continue
        t=7*n+6
        R0,R1=bounds(n,t,False)
        C0,C1=bounds(n,t,True)
        assert 0<C0<C1<R0<R1<=F(1,n)
        assert R1-C0<F(1,n*A)
        h0=n//2-(1-n//2%2)
        for h in sorted({1,h0,n-1,n,n+1,2*n}):
            a,b,c,d=rows(n,h)
            # sign of both Euler forms and relative size
            if h%2: assert 0<c*R0-d<c*R1-d<b-a*R1<b-a*R0
            else: assert 0<d-c*R1<d-c*R0<a*R0-b<a*R1-b
            total+=1
            if h!=h0: continue
            assert 0<b-a*C1 and fac(h)*(b-a*C0)<=2+4**n
            if gcd(comb(n+h,h),D)>1: detbad.append(n)
            for k in range(1,4*n+1):
                x,y=k*a+c,k*b+d
                if gcd(y,D)==gcd(x+y,D)==1: break
            else:
                fail_k.append(n)
                continue
            kmax=max(kmax,k)
            assert 0<y-x*C1 and fac(h)*(y-x*C0)<=2*k+(k+1)*(2*n+1)*4**n
            for V in (0,1,-1,y,-y,3*D**3-2*D+1):
                W,r,t0=transport(V,D,x,y)
                assert inverse(W,D,x,y)==V and 0<=r<D
                for C in C0,C1:
                    assert V*(1+C)-W*C==t0*D+(y-x*C)*r
                if V==1 and W>=fac(n+1)-1: fail_freeze.append(n)
        if n in (5,9,19,40,100,N):
            print("n",n,"odd h",h0,"log L/log n! (rounded)",round(log(L)/log(A),3),
                  "k",k,"first-digit bound log error/log n!",round((log((y-x*C0).numerator)-log((y-x*C0).denominator))/log(A),4))
    print("integer row, determinant and interval sign tests:",total)
    print("no k found for n:",fail_k,"max k used:",kmax)
    print("gcd(det,d_n)>1:",len(detbad),detbad[:18])
    print("V=1 fails to freeze in 1 step:",len(fail_freeze),fail_freeze[:10])

if __name__=="__main__": test(160)
