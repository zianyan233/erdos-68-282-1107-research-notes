"""AG. Exact fractions, including an exact evaluation of the infinite norm in the model."""
from lanes import R, tables, add, mul, put, inverse, norm, isqrt, gammafloor

def fresh(Q,R0,T):
    assert R0<Q and R0>0
    r=R(R0,Q)
    assert r.denominator==Q
    M=R0*T;D=Q*T*(1+T*T*(Q-R0))
    x=R(M,D);d=x*(1-r);u=r-x
    A=R0*(1+Q*T*T)
    assert M*M*(1-x)==A*u
    f=[0,u]+[(1-x)*x**(t-1) for t in range(2,13)]
    v=f[2]
    assert r==u+v/(1-x)
    assert all((R(f[t])*D**t).denominator==1 for t in range(len(f)))
    assert Q*r*r-A*r+M*M==0
    assert Q*r*r-A*r+D**2*(r-u-v)==0
    B=2*Q*u*d+A*d*x+Q*d*d;C=Q*d*d
    Y=[0]+[(1-x)*x**(t-1) for t in range(1,len(f))]
    O=add(put(f,[0,-A,Q]),Y,M*M)
    assert 2*x+C/B<1
    G=[B]+[(t+1)*x**t*B+t*x**(t-1)*C for t in range(1,len(f)-2)]
    assert O==[0,0,-B]+[y-z for y,z in zip(G,G[1:])]
    E=2*B
    assert norm(O)+G[-1]==E
    Z=inverse(f[:4])
    K=[M*M*y for y in put(Z,Y[:4])]
    X=[0]+[sum(abs(put(Z,[0]*k+[1])[n]) for k in range(n+1)) for n in range(1,4)]
    assert Q*abs(K[3])<=E/2*X[3]*(abs(K[2])+E/2*X[2])
    assert E*X[2]<abs(K[2])
    return E/(4*Q*u*v)
def model():
    c=0
    for gamma in (None,R(2,3)):
        for n in (180,256,400,600,900):
            b=gammafloor(n) if gamma is None else int(gamma*n)
            gap=isqrt(n)
            Q=1<<(2*b-n);R0=(Q>>gap)-1;T=1<<(n-b-gap//2)
            w=fresh(Q,R0,T)
            assert abs(w-1)<R(4,1<<gap)
            c+=1
    print('AG2 AG3 AG4 exact tests at gamma=log2, 2/3:',c)
def real():
    passing=0;leading=0;fail=[]
    for m,s in ((3,10),(9,50),(14,330),(24,690),(37,700),(48,900),(61,1250),(87,1600),(99,2000)):
        D,b=tables(m,s,5);d,_=tables(m,s,2)
        f=[R(x,D**t) for t,x in enumerate(b)];u,v=f[1:3]
        f0=f[:4];Z=inverse(f0);T=[0]+[d**2*t for t in f[3:]]
        K=put(Z,T);z=[0,-round(K[1]),-round(K[2]),0]
        O=add(put(f0,z),T);E=norm(O)
        X=sum(abs(put(Z,[0]*j+[1])[2]) for j in range(3))
        assert abs(z[2]+K[2])<=E*X
        if E*X<abs(K[2]):
            passing+=1
            assert z[2]
            # With only a polynomially small E, off-diagonals can dominate.
            # Test the substitution-independent quotient instead.
            leading+=abs(K[3]/(-2*K[2]*v/u**2)-1)<R(1,100)
        else:fail.append([m,s])
    print('actual factorial powers, finite 3-jet; top test passes',passing,'ratio within 1%',leading,'failed sufficient tests',fail)
if __name__=='__main__':model();real()
