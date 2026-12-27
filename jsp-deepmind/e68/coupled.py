"""Y: EGF cancellation, exact rank, prime certificates. Pure stdlib."""
from math import factorial as A, comb, gcd, lcm
from fractions import Fraction as Q

def g(k,l,n):
    if not k:return int(n==0)
    m,r=divmod(n+l,k)
    if r:return 0
    q,r=divmod(A(n)*m**l,A(m)**k)
    assert not r and 0<=q<=k**n
    return q

def simplify(a):
    h=gcd(*a)
    return [x//h for x in a] if h>1 else a

def pivot(basis,row):
    for j in sorted(basis):
        if row[j]:
            b=basis[j]
            q,t=b[j],row[j]
            row=simplify([q*x-t*y for x,y in zip(row,b)])
    for j,u in enumerate(row):
        if u:
            basis[j]=simplify(row)
            return True
    return False

def kernel(basis,d):
    a=[Q(int(i not in basis)) for i in range(d)]
    for j in sorted(basis,reverse=True):
        b=basis[j]
        a[j]=-sum((b[i]*a[i] for i in range(j+1,d)),Q(0))/b[j]
    D=lcm(*(t.denominator for t in a))
    return simplify([int(t*D) for t in a])

def advance(P,keys):
    n=len(P[0])
    out=[[0]*(n+1) for _ in keys]
    for i,(k,l) in enumerate(keys):
        t=keys.index((k,(l+1)%k)) if k else i
        for j,c in enumerate(P[i]):
            out[i][j]+=(j-l)*c
            out[t][j+1]+=k*c
    return out

def jet(P,keys,m):
    return sum(c*A(m)//A(m-j)*g(k,l,m-j)
        for (k,l),row in zip(keys,P) for j,c in enumerate(row[:m+1]) if c)

def test_key(K,N,divide=0):
    keys=[(0,0)]+[(k,l) for k in range(1,K+1) for l in range(k)]
    d=len(keys);D=d*(N+1)
    basis={}
    for m in range(d*N+d*(d-1)//2+1):
        w=[comb(m,j)*g(k,l,m-j) if j<=m else 0 for k,l in keys for j in range(N+1)]
        if not pivot(basis,w):continue
        if len(basis)==D:
            L=m
            basis.pop(next(reversed(basis)))
            break
    else:raise AssertionError('Y1 failed')
    c=kernel(basis,D)
    P=[[c[i*(N+1)+j]*(A(N)//A(j)) for j in range(N+1)] for i in range(d)]
    for _ in range(divide):
        P=[[a-b for a,b in zip([0]+row,row+[0])] for row in P]
    N+=divide
    assert all(jet(P,keys,m)==0 for m in range(L)) and jet(P,keys,L)
    prime_count=0
    for p in (7,11,13,17,19,23,29,31,37,41,43,47):
        if p<=N+K:continue
        n,l,k,v=min((p*k+j-l,l,k,v) for (k,l),row in zip(keys,P)
                    for j,v in enumerate(row) if k and v)
        if v%p==0:continue
        x=Q(jet(P,keys,n)*p**(k-l-1),A(n))
        assert x.denominator%p==0 and (x.denominator//p)%p!=0
        prime_count+=1
    J=d-1+d*N+d*(d-1)//2-L
    active=L>(d-1)*N+(d-1)*(d-2)//2
    orig=[jet(P,keys,m) for m in (L,L+1,L+2)]
    basis={}
    for s in range(J+1):
        assert all(jet(P,keys,m)==m**s*t for m,t in zip((L,L+1,L+2),orig))
        pivot(basis,[sum(row) for row in P])
        if len(basis)==d:break
        P=advance(P,keys)
    assert not active or len(basis)==d
    return L-D+1, active, s-d+1, J-d+1, prime_count, len(basis)==d

if __name__=='__main__':
    cases=[(k,n,h) for k in range(1,7) for h in (0,1,2)
           for n in (0,1,2,4,6,10,14) if (n+1)*(1+k*(k+1)//2)<=120]
    records=[]
    for k,n,h in cases:
        a,b,c,t,p,ok=test_key(k,n,h)
        records.append((k,n,h,a,b,c,t,p,ok))
    print('tests',len(records),'prime poles',sum(r[-2] for r in records))
    print('Y1 rank-guaranteed',sum(r[4] for r in records),'all rank successes',sum(r[-1] for r in records))
    print('K,N,h,extra vanishing,active,extra shifts,budget,primes,full')
    for r in records:
        if r[2]==0 and (r[1]==0 or r[3] or not r[-1] or r[5]) or r[4] and r[5]>0:
            print(*r)
