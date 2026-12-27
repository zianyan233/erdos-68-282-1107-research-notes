"""多项式模法，只用整数计算。预选尾项系数为二的幂，故 Q=1。"""
from math import gcd,prod,isqrt
from hashlib import sha256

def primes(n):
    d=2
    while d*d<=n:
        if not n%d:
            yield d
            while n%d==0:n//=d
        d+=1
    if n>1:yield n
def nth(n,j):
    x=1<<((n.bit_length()+j-1)//j)
    while True:
        y=((j-1)*x+n//x**(j-1))//j
        if y>=x:
            assert x**j<=n<(x+1)**j
            return x
        x=y
def crt(x,a,y,b):
    assert gcd(a,b)==1
    return (x+a*((y-x)*pow(a,-1,b)%b))%(a*b)
def mroot(A,C,p,e):
    v=next((x for x in range(1,p) if (A*x**3-C)%p==0),0)
    if not v:return 0
    q=p
    while q<p**e:
        s=pow(3*A*v*v,-1,p)
        v+=q*((C-A*v**3)//q*s%p)
        q*=p
    assert (A*v**3-C)%q==0
    return v
def setup(A,bits):
    for j in (1,5,3,7,9,11,13,15,17,19,23):
        b=3*j+1
        S=6*b*(b+1)*j*(j+1)*(2*j+1)
        F=81*j**6+243*j**5+315*j**4+225*j**3+93*j*j+21*j+2
        primes_b=set(primes(b*(b+1)))-{2}
        if any(A%p==0 for p in primes_b):continue
        w=prod(primes_b)**6
        B=w*S
        g=gcd(w*F,B)
        for r in range(3,10):
            C=2**r
            if C%(g&-g):continue
            V=64*prod(p for p in primes(S) if p!=2 and p not in primes_b)
            U=0
            for p in sorted(primes_b):
                e=0
                while not g%p**(e+1):e+=1
                v=mroot(A,C,p,e)
                if not v:break
                U=crt(U,V,v,p**e);V*=p**e
            else:
                u=(1<<bits)+(U-(1<<bits))%V
                m=A*u**3
                assert g==gcd(w*F,B) and (m-C)%g==0
                assert w==prod(p for p in primes(S) if 2*m%p)**6
                h=(m-C)//g*pow(w*F//g,-1,B//g)%(B//g)
                H0=nth(m**3,5)//2
                H=H0+(h-H0)%(B//g)
                assert (m-C-w*F*H)%B==0 and m**3>H**5
                assert H%2==0 or (m-F*H)%8==0
                return j,b,F,S,w,B,C,u,m,H
    raise ValueError(A)

def run(A,bits,tries):
    j,b,F,S,w,B,C,u,m,H=setup(A,bits)
    M=243*B; K=A*C*C
    D0=nth(m//(H*2*w*(F+S*(j+2))),6)
    x0=nth((D0+1)//K,3)//M+1
    assert x0>10000*tries
    for it in range(tries):
        z=M*(x0+it); D=K*z**3-1
        D5=D**5
        P=(((110*D-120)*D+135)*D-162)*D+243
        V=A*C*(z*z//243)*P
        t=(u*V-D5)%(B*D5)
        if C*t**3>=m: continue
        k=H*D
        v,rem=divmod(m-C*t**3-w*D5*F*k,B*D5)
        assert rem==0
        if v*4<j*k or v*4>2*(j+1)*k:continue
        l=(isqrt(5*(j*k)**2)-j*k)//4
        if not l+1<=v<=l+1+k//20:continue
        assert (C*V**3-A)%D5==0 and t%B==1 and t>0
        assert (D+1)%M==0 and (t+D5-u*V)%(B*D5)==0
        X=4*v*v+2*j*k*v-(j*k)**2
        Y=((2*j+1)*k)**2+2*(2*j+1)*k*v-4*v*v
        Z=((j+1)*k)**2-2*(j+1)*k*v-4*v*v
        assert Z%2==0 and all(w%p**3==0 for p in primes(b*(b+1)) if p!=2)
        assert (b+1)*X**3+Y**3+b*Z**3==k**5*(F*k+S*v)
        n=H**5*m
        parts=[w*(b+1)*X**3,w*Y**3,w*b*Z**3,H**5*C*t**3]
        assert min(parts)>0 and n==sum(parts)
        digest=sha256(''.join(format(j,'x')+';' for j in [n]+parts).encode('ascii')).hexdigest()
        print(A,j,C,bits,it,n.bit_length(),digest,flush=True)
        return
    print('no-hit',A,j,C,bits,tries,flush=True)
if __name__=='__main__':
    import sys
    if sys.argv[1]=='replay':
        bits,tries=0,0
    else:bits,tries=map(int,sys.argv[1:3])
    with open('cubic-1e9.log') as fp: gaps=list(map(int,fp.readlines()[1].split()[1:]))
    print('# A j C input_bits x_offset n_bits sha256(n;F1;F2;F3;F4; lowercase hex)')
    if sys.argv[1]=='replay':
        for A in gaps:
            run(A,2000 if A==85 else (1350 if A in (5,6,7) else 1500),
                1200000 if A==85 else 300000)
    else:
        for A in (list(map(int,sys.argv[3:])) or gaps):run(A,bits,tries)
