"""互异分拆的 Gauss 同余与高位重排；主算法整数精确。"""
from math import comb, factorial
from collections import defaultdict

def egf(n,lo):
    a=[1]+[0]*n
    b=[0]*(n+1)
    for j in range(lo,n+1):
        c=comb(n,j)
        for t in range(n,j-1,-1):
            a[t] -= c*a[t-j]
            b[t] -= c*(a[t-j]+b[t-j])
            c=c*(t-j)//t
    return a,b
def seqs(n):
    f=egf(n,2)
    g=egf(n,1)
    u=tuple(z[:] for z in f)
    for t in range(1,n+1):
        for j in range(2):
            u[j][t]+=t*u[j][t-1]
        assert g[0][t]==f[0][t]-t*f[0][t-1]
        assert g[1][t]==f[1][t]-t*(f[0][t-1]+f[1][t-1])
    return u,g
def high_key(n,p):
    n,t=divmod(n,p)
    v=[]
    while n:
        n,r=divmod(n,p)
        if r:v.append(r)
    return t,tuple(sorted(v))
def value(f,a,b,i):return a*f[0][i]+b*f[1][i]
def verify(n=720):
    u,g=seqs(n)
    tests=[0]*4
    bad={}
    for p in range(2,n+1):
        if any(p%i==0 for i in range(2,p)):continue
        for j in range(p,n+1,p):
            d=p
            while j%(p*d)==0:d*=p
            for k in range(2):
                assert (u[k][j]-g[k][j//p])%d==0
                assert (g[k][j]-g[k][j//p])%d==0
                tests[0]+=1
                if (u[k][j]-u[k][j//p])%d:
                    if k not in bad:bad[k]=(p,j,d,u[k][j],u[k][j//p],g[k][j//p])
        if p<=n**.5:
            keys={}
            for j in range(n+1):
                key=high_key(j,p)
                z=tuple(t[j]%p for t in u)
                if key in keys:
                    assert keys[key]==z;tests[1]+=1
                keys[key]=z
        d=p
        while d<=n:
            for s in range(min(p,n+1-d)):
                for a,b in [(1,0),(0,1)]:
                    v=sum(comb(s,j)*value(u,a+b,b,j) for j in range(s+1))
                    assert (value(u,a,b,d+s)+v)%p==0
                    tests[2]+=1
            d*=p
    for p in [2,3,5,7,11]:
        for s in range(1,min(p,n-p)):
            for a,b in [(1,0),(0,1)]:
                v=sum(comb(s,j)*value(u,a+b,b,j) for j in range(s+1))
                if (value(u,a,b,p*p+s)+v)%(p*p):tests[3]+=1
    print('N',n,'p^e,perms,shift,failed stronger mod p^2',tests)
    print('U self-Gauss failure (p,N,p^e,U_N,U_small,B_small)',bad)
if __name__=='__main__':verify()
