"""AF. Fractions only for coefficients and inequalities, no floating root tests."""
from bins import tables
from math import comb, isqrt
from fractions import Fraction as R
from itertools import product
from random import Random
rnd=Random(20261226)
def add(a,b,c=1):return [x+c*y for x,y in zip(a,b)]
def mul(a,b):
    return [sum(a[i]*b[t-i] for i in range(t+1)) for t in range(len(a))]
def put(f,P):
    E=[0]*len(f)
    for a in P[::-1]:
        E=mul(E,f);E[0]+=a
    return E
def inverse(f):
    z=[R(0),1/f[1]]+[R(0)]*(len(f)-2)
    for n in range(2,len(f)):
        z[n]=-put(z,f)[n]/f[1]
    assert put(z,f)==put(f,z)==[0,1]+[0]*(len(f)-2)
    return z
def norm(a):return sum(map(abs,a))
def evalat(P,x):return sum(c*x**n for n,c in enumerate(P))
def real():
    reps=0;laps=0;sgn=0;err=0
    for m,s in [(2,7),(3,13),(5,21),(6,42),(10,85),(12,110),(13,125)]:
        a=3;n=6
        D,atoms=tables(m,s,n+a)
        r=[R(x,D**t) for t,x in enumerate(atoms)]
        f=r[:n+1];u,v=f[1:3];z=inverse(f)
        T=[[R(0)]+[D**j*r[j+t] for t in range(1,n+1)] for j in range(1,a+1)]
        Y=[put(z,t) for t in T]
        for j in range(a):
            assert put(f,Y[j])==T[j]
            for k in range(1,n+1):
                C=(-1)**(k-1)*comb(2*k-2,k-1)//k
                lead=C*T[j][1]*v**(k-1)/u**(2*k-1)
                sgn+=lead*Y[j][k]>0
                err+=abs(Y[j][k]/lead-1)<R(1,10)
                laps+=1
        for _ in range(12):
            b=[[rnd.randrange(-10,11) for t in range(n-j)] for j in range(a)]
            ot=[R(0)]*(n+1);oy=ot.copy()
            for j in range(a):
                ot=add(ot,mul(put(f,b[j]),T[j]))
                oy=add(oy,mul(b[j]+[0]*(n+1-len(b[j])),Y[j]))
            p=[-round(x) for x in oy]
            ot=add(ot,put(f,p));oy=add(oy,p)
            assert put(f,oy)==ot and put(z,ot)==oy
            assert norm(ot)<=norm(oy)
            h=sum(r)
            E=evalat(p,h)
            for j in range(1,a+1):E+=evalat(b[j-1],h)*D**j*(h-sum(r[:j+1]))
            assert E==evalat(p,h)+sum(evalat(b[j-1],h)*sum(D**j*q for q in r[j+1:]) for j in range(1,a+1))
            reps+=1
    print('real finite:',reps,'AF1 reciprocal and full finite projection; AF2 tests',laps,'same sign',sgn,'within 10%',err)
def gammafloor(n):
    # rigorous for requested n: log2=2*atanh(1/3), remainder bounded by 3^(-79)
    h=2*sum(R(1,3**(2*k+1)*(2*k+1)) for k in range(40))
    assert int(n*h)==int(n*(h+R(1,3**79)))
    return int(n*h)
def model(N,j,slow=8):
    a=gammafloor(j);q=a+1
    L=1<<(isqrt(N)//slow); x=R(1,1<<N);M=1<<gammafloor(N);D=M<<N
    W=R(1,L)
    f=[R(0),W-x]+[(1-x)*x**(i-1) for i in range(2,2*q+5)]
    assert all((c*D**k).denominator==1 for k,c in enumerate(f))
    Y=[0]+[(1-x)*x**(i-1) for i in range(1,len(f))]
    e=[1]+[0]*(len(f)-1)
    assert Y==add([L*t for t in f],mul(add(Y,f,-1),add(e,Y,-1)),L*x)
    w=[0,1]+[0]*(q+1);u=[1]+[0]*(len(w)-1)
    P=[[L*t for t in w]]
    for i in range(a):
        B=[0]*len(w)
        for k in range(i+1):B=add(B,mul(add(P[k],w,-int(k==0)),add([-v for v in P[i-k]],u,int(k==i))))
        P.append([L*t for t in B])
    B=[-sum(M**j*x**k*P[k][i] for k in range(q)) for i in range(len(w))]
    assert all(v.denominator==1 for v in B) and not B[-1]
    assert evalat(B,W)==-M**j
    top=add(put(f,B),Y,M**j)
    if slow==1: return norm(top)
    assert 0<norm(top)<R(1,64)
    assert D**j+B[1]!=0
    return L,x,M,f,Y
def profile():
    count=0
    bad=[j for j in (1,2,3,6,10) if model(1024,j,1)>=R(1,64)]
    print("pre-asymptotic N=1024, L=2^32, window >=1/64:",bad)
    for N,j in product([1024,2048],[1,2,3,6,10]):
        model(N,j);count+=1
    print('rational outright cancellation but nonzero optimal window:',count)
    N=1024;b=8
    L,x,M,f,Y=model(N,10)
    v=put(inverse(f[:b+2]),Y[:b+2])
    # monotone digit priorities j=3,2,1 within every row
    keys=sorted((k+gammafloor(j)+1,-j,k) for j in (1,2,3) for k in range(b-gammafloor(j)))
    H=1<<(N//5);passed=0
    for t,(n,j,k) in enumerate(keys):
        big=abs(M**(-j)*v[n+1-k])
        others=sum(H*abs(M**(-i)*v[n+1-p]) for _,i,p in keys[:t])
        assert 2*others<=big and others+H*big<=R(1,2)
        passed+=1
    print('disjoint lanes, exact dominance and interval tests',passed)
if __name__=='__main__':real();profile()
