"""AC. Exact independent moving-cut checks.  Python >=3.9, no deps."""
from coupled import A, Q, g, comb, pivot, kernel, lcm
from functools import lru_cache

@lru_cache(None)
def eg(k,l,u,t):
    if not k:return Q(int(not t))
    if not t:return Q(0)
    return Q(g(k,l,u+t),comb(u+t,t))

def orbit(P,keys,u):
    out=[[0]*(len(P[0])+1) for _ in keys]
    for i,(k,l) in enumerate(keys):
        ip=keys.index((k,(l+1)%k)) if k else 0
        b=g(*keys[ip],u[k])
        for j,x in enumerate(P[i]):
            out[i][j]+=(j-l-(u[k] if k else 0))*x
            out[ip][j+1]+=k*x
            out[0][j+1]+=k*x*b
    return out

def moment(P,keys,u,t):
    return sum(z*(A(t)//A(t-j))*eg(k,l,u[k],t-j)
        for (k,l),p in zip(keys,P) for j,z in enumerate(p[:t+1]) if z)

def test(K,r,u):
    keys=[(0,0)]+[(k,l) for k in range(1,K+1) for l in range(k)]
    n=max(u)
    d=len(keys);D=d*(r+1);L=D-1
    J=d-1+d*r+d*(d-1)//2-L
    R=r+J+n+K+2*K*d
    clear=lcm(*range(1,n+L+1))
    assert clear<=4**(n+L)
    M={}
    for t in range(L):
        v=[clear*comb(t,j)*eg(k,l,u[k],t-j) if j<=t else Q(0)
           for k,l in keys for j in range(r+1)]
        assert all(x.denominator==1 and 0<=x<=clear*K**n*(2*K)**L for x in v)
        pivot(M,list(map(int,v)))
    c=kernel(M,D);H=max(map(abs,c))
    P=[[c[i*(r+1)+j]*(A(r)//A(j)) for j in range(r+1)] for i in range(d)]
    assert H>0 and all(not moment(P,keys,u,t) for t in range(L))
    sample=range(L,L+5)
    a=[moment(P,keys,u,t) for t in sample]
    rows={};rank=None
    for s in range(J+1):
        assert all(moment(P,keys,u,t)==x*t**s for t,x in zip(sample,a))
        assert all(abs(x)<=R**s*A(r)*H*(K**n if not i else 1)
                   for i,p in enumerate(P) for x in p)
        pivot(rows,[sum(p) for p in P])
        if len(rows)==d and rank is None:rank=s
        P=orbit(P,keys,u)
    if L>(d-1)*r+(d-1)*(d-2)//2: assert rank is not None
    return rank,len(rows),H.bit_length()

def check_grid(K,n,M):
    keys=[(k,l) for k in range(1,K+1) for l in range(k)]
    sm=Q(0);orig=Q(0)
    for k,l in keys:
        grid=A(n)*sum((Q(m**l,A(m)**k) for m in range(M+1)),Q(0))
        cut=sum((eg(k,l,n,j)/A(j) for j in range(1,k*M-l-n+1)),Q(0))
        assert (grid-cut).denominator==1
        if not l:sm+=grid
    orig=A(n)*sum((Q(1,A(m)-1) for m in range(2,M+1)),Q(0))
    residue=A(n)*sum((Q(1,A(m)**K*(A(m)-1)) for m in range(2,M+1)),Q(0))
    assert orig+2*K*A(n)-sm==residue

if __name__=='__main__':
    records=[]
    for K in (1,2,3):
        for r in ((2,4,8) if K<3 else (4,11)):
            for u in ([0]*(K+1),list(range(4,5+K)),[19,16,9,0][:K+1]):
                rec=K,r,u,*test(K,r,u)
                print(*rec)
                records.append(rec)
    print('exact shifted rank tests',len(records),'full',sum(r[3] is not None for r in records))
    for n in range(0,100,2):
        assert g(2,0,n)==comb(n,n//2)
        assert (n+1)*g(2,0,n)>=2**n
    print('exponential edge K=2,n=98:',2*g(2,0,98))
    for K in range(1,6):
        for n in range(13):check_grid(K,n,n+4)
    print('finite grids with same geometric cutoff:',5*13)

