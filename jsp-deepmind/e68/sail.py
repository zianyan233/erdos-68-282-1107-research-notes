"""AL. Small exact series and finite-dimensional rank/transpose checks, no claim on S."""
from math import factorial as f, comb as binom
from fractions import Fraction as Fr
from itertools import combinations_with_replacement
from bridge import D,z,comb,mul,minus

def mat(n):
    h=n//2; N=n+h; t=N+h+1; k=t-n; A=f(n)
    J=range(2*t+6)
    P=[Fr((-1)**i*binom(h,i)*f(t-i-1),f(t-1)) if i<=h else 0 for i in J]
    Q=[Fr(binom(N,i)*f(t-i-1),f(t-1)) if i<=N else 0 for i in J]
    Phi=[Fr(binom(h+i,i),binom(t+i,i)*f(i)) for i in J]
    E=[Fr(A,f(n+i)) for i in J]
    B=[E[i//2]**2 if not i%2 else 0 for i in J]
    W=[E[i//2]*E[i//2+1] if i%2 else 0 for i in J]
    exp=[Fr(1,f(i)) for i in J]
    B0=[exp[i//2]**2 if not i%2 else 0 for i in J]
    W0=[exp[i//2]*exp[i//2+1] if i%2 else 0 for i in J]
    cE=[-A*exp[i] if i<n else 0 for i in J]
    cB=[-A*A*B0[i] if i<2*n else 0 for i in J]
    cW=[-A*A*W0[i] if i<2*n else 0 for i in J]
    def powz(a,r): return [0]*r+a[:-r]
    def add(a,b):return comb((1,a),(1,b))
    p=P,D(P); q=Q,minus(D(Q),z(Q))
    y=Phi,comb((1,D(Phi)),(t,Phi),(-1,z(Phi)))
    assert D(y[0])==comb((1,y[1]),(1,z(y[0])),(-t,y[0]))
    assert D(y[1])==comb((h,z(y[0])))
    assert minus(mul(p[0],y[1]),mul(y[0],p[1]))==[t]+[0]*(len(J)-1)
    assert D(cE)==comb((1,z(cE)),(n,powz([1]+[0]*(len(J)-1),n)))
    assert D(cB)==comb((2,z(cW)),(2*n,powz([1]+[0]*(len(J)-1),2*n)))
    assert D(cW)==comb((-1,cW),(2,z(cB)))
    for x,u in zip(p,q):
        assert mul(exp,x)[:t]==u[:t]
        r=comb((1,mul(cE,x)),(A,u))
        assert r[:t]==powz(mul(E,x),n)[:t]
    sig=(-1)**h
    a=t*binom(t-1,h)*binom(t-1,n)
    d=f(n)//f(2*h)
    H=[p,y]+[tuple(mul(x,v) for x in p) for v in (E,B,W)]
    K0=sum(P); K1=(t-1)*K0-sum(D(P))
    # at z=1 exact polynomial p and truncated scalar input values, not truncated product
    l=sum(E)-sum(B)
    G0=sig*d*sum(Phi)-a*K0*l;G1=-sig*d*sum(D(Phi))-a*K1*l
    assert G0==sig*d*sum(y[0])-a*l*sum(p[0])
    assert (t-1)*G0-G1==sig*d*(sum(y[1])-Phi[-1])-a*l*sum(p[1]) # z Phi loses last term in jet
    return H

def words(k,s=5):
    return list(combinations_with_replacement(range(s),k)) if k>=0 else []
def step(w,j): return tuple(sorted(w+(j,)))
def pivrank(rows,p):
    # finite tests only; nonsingular minor mod p certifies a lower bound over Q
    piv={}
    for row in rows:
        while row:
            i=min(row); t=row[i]%p
            if not t: del row[i];continue
            if i not in piv:
                inv=pow(t,-1,p)
                piv[i]={a:(v*inv)%p for a,v in row.items() if v%p}
                break
            for a,v in piv[i].items():
                x=(row.get(a,0)-t*v)%p
                if x: row[a]=x
                else: row.pop(a,None)
    return len(piv)
def test(H,m,l,R,p):
    B=words(m)
    idx={w:i for i,w in enumerate(B)}
    def at(w,j,r,lenz):return (2*idx[w]+j)*lenz+r
    def mod(x):
        x=Fr(x);return x.numerator*pow(x.denominator,-1,p)%p
    h=[[[mod(x) for x in g[:l]] for g in a] for a in H]
    def cols():
        T={w:i for i,w in enumerate(words(m+1))}
        for w in B:
            for j in range(2):
                for d in range(R+1):
                    yield {l*T[step(w,i)]+d+r:v for i in range(5)
                         for r,v in enumerate(h[i][j][:l-d]) if v}
    R2=l-R-2
    def dual():
        for w in words(m-1):
            for t in range(l):
                yield {at(step(w,i),j,d,R2+1):h[i][j][t-d] for i in range(5)
                    for j in range(2) for d in range(min(R2,t)+1) if h[i][j][t-d]}
    rk=pivrank(cols(),p)
    expected=(2*len(B)-len(words(m-1)))*l
    defect=expected-rk
    dim=(R2+1)*2*len(B)
    nul=dim-pivrank(dual(),p)
    assert defect==nul,(m,l,R,p,defect,nul)
    assert rk<=2*(R+1)*len(B)
    return defect,expected
if __name__=='__main__':
    Hs={n:mat(n) for n in (*range(2,24),30,37,44)}
    print('exact H,two gauges, q and shifted congruence, signed two rows:',len(Hs))
    cases=[]
    for n in (10,11,17,24):
        H=Hs[n] if n in Hs else mat(n)
        for m in (1,2,3):
            for l in (5,8,10):
                for r in (l//2-1,l//2,l-2):
                    if r>=l-1:continue
                    a=test(H,m,l,r,1009)
                    cases.append(a)
                    if n==17: print('n,m,l,R,rank defect,correct rank:',n,m,l,r,*a)
    print('transpose identities:',len(cases),'positive defects:',sum(x>0 for x,_ in cases))
