"""原始互异分拆逐项，与整算子及平坦核独立比较。"""
from math import factorial as fac,comb
from random import Random
from part_orbit import egf
rng=Random(68)

def op(f,x):
    return [sum(comb(n,j)*f[n-j]*x[n] for n in range(j,len(x))) for j in range(len(x))]
def det(m):
    v=[list(z) for z in m]
    d=1
    sign=1
    for k in range(len(v)-1):
        if not v[k][k]:
            i=next(i for i in range(k+1,len(v)) if v[i][k])
            v[i],v[k]=v[k],v[i]
            sign=-sign
        for i in range(k+1,len(v)):
            for j in range(k+1,len(v)):
                w=v[i][j]*v[k][k]-v[i][k]*v[k][j]
                assert w%d==0
                v[i][j]=w//d
        d=v[k][k]
    return sign*v[-1][-1]
def coeff(f,m,n):
    if n==0:return f[0]
    return sum(f[i]*(fac(n)//fac(i))*comb(i+j-1,j)*comb(j,n-i)*(-1)**(n-i)
           for i in range(1,n+1) for j in range(n-i,m))
def rows(f,s,n):
    return [[comb(k,i)*f[k-i] if i<=k else 0 for k in range(n)] for i in range(s)]
def tests(N=60):
    g,h=egf(N,2)
    checks=[0]*5
    for a,b in [(1,1),(5,4),(49,39),(872,695)]:
        f=[a*c+b*d for c,d in zip(g,h)]
        u=[a]
        for i in range(1,N+1):u.append(f[i]+i*u[-1])
        inv=[1]
        for j in range(1,N+1):
            inv.append(-sum(comb(j,i)*a**(i-1)*f[i]*inv[j-i] for i in range(1,j+1)))
        for s in range(1,N+1):
            x=[a**i*inv[s-i]*comb(s,i) for i in range(s+1)]
            assert op(f,x)==[0]*s+[a**(s+1)]
            assert op(u,x)[0]==a**(s+1)*fac(s)
            checks[0]+=1
            for _ in range(5):
                n=rng.randrange(s,N+1)
                x=[rng.randrange(-9,10) for _ in range(n+1)]
                c=op(f,x)
                y=op(u,x)
                assert all(y[j]==c[j]+(j+1)*y[j+1] for j in range(n))
                assert (y[0]-sum(fac(i)*c[i] for i in range(s)))%fac(s)==0
                checks[1]+=1
                if n<2*s+1 and all((s+1)%d for d in range(2,s+1)):
                    assert (c[s]-a*x[s])%(s+1)==0
                    checks[2]+=1
        for m in range(1,10):
            kmax=m+12
            t=[comb(k+m-1,m-1)*u[k] for k in range(kmax)]
            fm=[coeff(f,m,k) for k in range(kmax)]
            for k in range(kmax):
                assert fm[k]==sum(comb(m,j)*(-1)**j*fac(k)//fac(k-j)*t[k-j] for j in range(min(k,m)+1))
                checks[3]+=1
            for s in range(1,13):
                n=m+s
                M=rows(fm,s,n)+rows(t,m,n)
                z=a**n
                for i in range(s):z=z*fac(m+i)//fac(i)
                assert abs(det(M))==z
                checks[4]+=1
    print("Appell: inverse,congruence,prime,flat,det",checks,"sum",sum(checks))
if __name__=='__main__':tests()
