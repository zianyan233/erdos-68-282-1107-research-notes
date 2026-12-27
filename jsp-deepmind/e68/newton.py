"""Integer reversed-polynomial tests, and interval minimization of the positive node cost."""
from fractions import Fraction as Q
from math import factorial, prod
from itertools import product
def base(s,j):
    u=factorial(j)
    return prod(u-factorial(l) for l in range(2,s))
def test(D,V,j):
    u=factorial(j)
    return Q(abs(sum(v*u**k for k,v in enumerate(V))),u**D*(u-1))
def trial():
    tests=0
    for D in range(5):
        for V in product(range(-2,3),repeat=D+1):
            if not any(V): continue
            s=next(j for j in range(2,D+3) if test(D,V,j))
            C=sum(test(D,V,j) for j in range(2,D+6))
            L=sum(Q(base(s,j),factorial(j)**D*(factorial(j)-1)) for j in range(s,D+6))
            assert C>=L
            flip=1 if sum(v*factorial(s)**k for k,v in enumerate(V))>0 else -1
            equal=all(sum(v*x**k for k,v in enumerate(V))==flip*prod(x-factorial(l) for l in range(2,s)) for x in range(D+1))
            assert (C==L)==equal
            tests+=1
    print('polynomials',tests,'D<=4, finite cost j<=D+5')
def envelope(D,s,L=1):
    q=sum(Q(base(s,j),factorial(j)**D*(factorial(j)-1)) for j in range(s,s+L))
    j=s+L-1
    r=factorial(j+1)
    return q,q+Q(4,3*r**(D-s+2)*(r-1))
def findmin(D,L=1):
    vs=[(s,*envelope(D,s,L)) for s in range(2,D+3)]
    s,lo,hi=min(vs,key=lambda y:y[1])
    if all(hi<t[1] for t in vs if t[0]!=s):
        print('D',D,'proven minimizer s',s,'cost upper bit-exponent <=',hi.numerator.bit_length()-hi.denominator.bit_length()+1)
    elif L<32: findmin(D,L*2)
    else: raise AssertionError((D,s,'insufficient separation'))
def b(n,J):
    return sum(Q(factorial(n)*base(n,j),factorial(j)**(n-1)) for j in range(n,J+1))
def accel(J=24):
    S=sum(Q(1,factorial(j)-1) for j in range(2,J+1))
    p=Q()
    B=1
    for N in range(2,J+1):
        B*=factorial(N)-1
        p+=(-1)**N*b(N,J)/B
        h=sum(Q(base(N+1,j),factorial(j)**(N-1)*(factorial(j)-1)) for j in range(N+1,J+1))
        assert S-p==(-1)**(N-1)*h/B
    print('finite acceleration checked all N to',J)
if __name__=='__main__':
    trial()
    accel()
    for D in [1,2,4,8,16,24,32,48,64,96]:
        findmin(D)
    for n in (4,8,16,32,64,96):
        z=b(n,n+16)
        e=n**4*(1-z-Q(1,n*n)-Q(3,n**3))
        assert Q(4*n**4*factorial(n),3*factorial(n+17))<Q(1,10**12)
        print('n',n,'b_n',round(float(z),9),'fourth scale',round(float(e),8))
