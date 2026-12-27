"""AH, exact denominator and residue testing on actual factorial boxes."""
from math import factorial as fac, log, sqrt, lcm
from fractions import Fraction as R
def vp(n,p):
    assert n
    e=0
    while n%p==0:e+=1;n//=p
    return e
def fv(n,p):
    e=0
    while n>=p:n//=p;e+=n
    return e
def primes(n):
    b=[True]*(n+1)
    for i in range(2,n+1):
        if b[i]:
            yield i
            for t in range(i*i,n+1,i):b[t]=False
def check(s,m,t):
    lo=(t-1)*s;hi=t*s
    v=[1]
    n=0
    while v[-1]<=1<<hi:
        n+=1;v.append(v[-1]*n)
    n-=1
    atoms=[]
    for a in range(m+1,n+1):
        w=1;k=0
        while w*v[a]<=1<<hi:
            w*=v[a];k+=1
            if w>1<<lo:atoms.append((a,k,w))
    D=lcm(*(w for a,k,w in atoms))
    V=R(sum(D//w for a,k,w in atoms),D)
    c=0;drop=[];skip=0;loss=[]
    for p in primes(n):
        den=vp(V.denominator,p);e=vp(D,p)
        if den<e:loss.append((p,e,den))
        if p<=max(8,m):continue
        k=max((k for a,k,w in atoms if a==p),default=0)
        if not k:continue
        i=max(a-p for a,l,w in atoms if a>=p and l==k)
        if i>=p or any(l*fv(a,p)>=k for a,l,w in atoms if a>=2*p):
            skip+=1;continue
        assert e==k
        assert [(a,l) for a,l,w in atoms if l*fv(a,p)==k]==[(p+j,k) for j in range(i+1)]
        z=sum(pow(fac(j),-k,p) for j in range(i+1))%p
        assert (z!=0)==(den==k)
        if not z: drop.append((s,m,t,p,k,i,den))
        c+=1
    return c,drop,skip,loss,log(D,2)/(s*t),log(V.denominator,2)/(s*t)
def matrix(p,I,J):
    assert I<=p
    b=[pow(fac(j),-1,p) for j in range(I)]
    rows=[[] for _ in range(I)]
    total=0
    for k in range(J):
        z=0
        for j in range(I):
            z=(z+pow(b[j],k,p))%p
            if z==0:rows[j].append(k);total+=1
    for g in range(1,min(I,7)):
        for i in range(I-g):
            for k in set(rows[i])&set(rows[i+g]):
                assert sum(pow(b[j],k,p) for j in range(i+1,i+g+1))%p==0
    return total
if __name__=='__main__':
    cnt=skip=lost=0;drop=[]
    for s in range(45,551,3):
        for t in (1,2,3):
            m=max(2,int(sqrt(s)/log(s)))
            c,dd,sk,ls,A,B=check(s,m,t)
            cnt+=c;skip+=sk;lost+=len(ls);drop+=dd
    print('actual p tests',cnt,'excluded (large n not below or i>=p)',skip,'drops(all p)',lost,'drops(qualified)',len(drop))
    print('s m t p k i e-reduced:',drop[:6], 'max exponent k:',max(drop,key=lambda z:z[4]))
    assert drop
    for s in (1024,2048,4096,8192):
        m=int(sqrt(s)/log(s))
        c,dd,sk,ls,A,B=check(s,m,1)
        print('s m c qualified-loss all-loss log2(lcm)/s log2(den)/s',s,m,c,len(dd),len(ls),round(A,7),round(B,7))
    for p,I,J in ((73,68,216),(127,122,120),(251,64,500),(541,501,60),(983,982,240)):
        print('p,I,J,zero pairs',p,I,J,matrix(p,I,J))
