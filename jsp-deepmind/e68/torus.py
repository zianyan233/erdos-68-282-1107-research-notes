"""AM 有限检验：真移位、零点可逆缩放、反向消零与单点张满。"""
from fractions import Fraction as Q
from math import factorial as fac, comb, lcm
from sail import words, step, pivrank
from bridge import mul

def add(x,y): return [a+b for a,b in zip(x,y)]
def scale(a,x): return [a*b for b in x]
def shift(x,t):
    return ([0]*t+x)[:len(x)]
def zj(x):return shift(x,1)
def D(x):return [i*v for i,v in enumerate(x)]

def data(n,K,l):
    A=fac(n); names=[(a,j) for a in range(1,K+1) for j in range(a)]
    u=range(l)
    P=[[Q(1,A**b) if i==n*b else 0 for i in u] for b in range(K)]
    G={}
    for a,j in names:
        col=[Q(0)]*l
        for i in range(n+1,(l+n+j-1)//a+1):
            t=a*i-n-j
            col[t]=Q(A*i**j,fac(i)**a)
            coef=Q(fac(t)*col[t])
            m=coef*comb(n+t,n)
            assert m.denominator==1 and m<=K**(n+t)
        G[a,j]=col
    for a,j in names:
        nxt=G[a,j+1] if j+1<a else add(G[a,0],P[a-1])
        assert D(G[a,j])==add(scale(-n-j,G[a,j]),scale(a,zj(nxt)))
    for b in range(K):
        assert D(P[b])==scale(b*n,P[b])
    denom=lcm(*[Q(fac(i)*g[i]).denominator for g in P+list(G.values()) for i in u])
    assert lcm(*range(1,n+l+1))%denom==0
    E=[Q(1,fac(i)) if i<=n else Q(0) for i in u]
    em=[Q((-1)**i,fac(i)) for i in u]
    unit=P[0]
    for t in (-3,0,1,Q(1,2)):
        s=add(unit,scale(Q(t,A),shift(em,n)))
        b=scale(t,mul(E,em))
        assert s[0]==1
        assert add(mul(G[1,0],s),b)==add(G[1,0],scale(t,unit))
    # Rational gauge for a constant character s=2, on e only; clear z^{-n}.
    aE=scale(A,E)
    assert add(D(aE),scale(-n,aE))==add(mul(add(zj(unit),scale(-n,unit)),aE),
                                          scale(-1,shift(unit,n+1)))
    return P+list(G.values()), [0]*K+[int(j==0) for a,j in names]

def rank_tests(n,K,m,l,b,p=1009):
    # Eliminate V_{<=b} by triangular identities; remaining constraints gap b+1..l-1.
    G,c=data(n,K,l)
    d=len(G)
    def mod(x):
        x=Q(x)
        return x.numerator*pow(x.denominator,-1,p)%p
    H=[[mod(x) for x in g] for g in G]
    U=words(m,d); V=words(m+1,d)
    idx={s:i for i,s in enumerate(V)}
    def at(v,t):return (l-b-1)*idx[v]+t-b-1
    def cc(s):return all(c[i] for i in s)
    def cols(aug):
        for w in U:
            for i in range(b+1):
                row={at(step(w,j),t):hj[t-i] for j,hj in enumerate(H)
                      for t in range(b+1,l) if hj[t-i]}
                if cc(w) and aug:
                    row[-2]=1
                    row[-1]=sum(sum(H[j][:b+1-i])*v for j,v in enumerate(c))
                yield row
    rk=pivrank(cols(False),p)
    inc=pivrank(cols(True),p)-rk
    # Orthogonal to the image iff a reversed Z has zero in the top b+1 places,
    # and G Z has zero in the same places. Equivalent to gap after rotation.
    r=l-b-2
    def dual():
        for w in U:
            for t in range(r+1,l):
                yield {idx[step(w,j)]*(r+1)+i:hj[t-i] for j,hj in enumerate(H)
                       for i in range(r+1) if hj[t-i]}
    assert rk==pivrank(dual(),p)
    # Independent check of one-point obstruction via (1-z) transform: C,V at 1
    # proportional to c^m and c^{m+1}; obstruction dimension equals 2-inc.
    r+=1
    def dual_ext(aug):
        for w in U:
            for t in range(r+1,l):
                yield {idx[step(w,j)]*(r+1)+i:hj[t-i] for j,hj in enumerate(H)
                       for i in range(r+1) if hj[t-i]}
            row={idx[step(w,j)]*(r+1)+i:sum(hj[:r+1-i]) for j,hj in enumerate(H)
                 for i in range(r+1)}
            if cc(w) and aug:row[-1]=-1
            yield row
        for v in V:
            row={idx[v]*(r+1)+i:1 for i in range(r+1)}
            if cc(v) and aug:row[-2]=-1
            yield row
    assert pivrank(dual_ext(True),p)-pivrank(dual_ext(False),p)==inc
    return inc,(l-1-b)*len(V)-rk
if __name__=='__main__':
    for n in (1,2,3,5,9,13,19,24):
        for K in range(1,8):
            data(n,K,72)
    print('移位系统、EGF 整性、常参数规范式与局部整缩放：56 组有理幂级数截断通过')
    rows=[]
    for n,K,maxm in [(1,1,4),(3,1,4),(2,2,4),(5,2,4),(7,3,2)]:
        for b in (2,4,7,10):
            for l in (b+b//2+2,2*b+1):
                for m in range(1,maxm+1):
                    r,w=rank_tests(n,K,m,l,b)
                    rows.append((n,K,m,l,b,r,w))
    print('模 1009 转置、单点缺秩等价检验:',len(rows))
    print('单点秩分布:',[sum(t[5]==k for t in rows) for k in range(3)])
    print('全局像有亏损但单点张满:',sum(t[5]==2 and t[6]>0 for t in rows))
    print('n K m l b 单点秩 全局像亏损')
    for row in rows:
        if row[0]==2 and row[4]==7:print(*row)
