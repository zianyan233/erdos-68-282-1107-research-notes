"""核验 387 的有限域尾项投影；只需标准库。程序不用任何外部素数假设。"""
import math
def fact(m):
    k=2
    while k*k<=m:
        if m%k==0:
            e=0
            while m%k==0: m//=k;e+=1
            yield k,e
        k+=1
    if m>1:yield m,1
def prime(n): return n>=2 and not any(n%k==0 for k in range(2,math.isqrt(n)+1))
def full(n,r):return not n or all(e>=r for p,e in fact(n))
def phi(n):return math.prod(p**(e-1)*(p-1) for p,e in fact(n))
def mob(n):
    f=list(fact(n))
    return 0 if any(e>1 for p,e in f) else (-1)**len(f)
def scores(r,N,H):
    prs=[p for p in range(1+r,H+1,r) if prime(p)]
    coeff={m:mob(m)*(phi(r)//phi(m)) for m in range(1,r+1) if r%m==0}
    a=[0]*(N+1)
    for p in prs:
        c=[0]*p;c[0]=phi(r)
        for t in range(1,p):
            y=pow(t,(p-1)//r,p)
            m=next(m for m in coeff if pow(y,m,p)==1)
            c[t]=coeff[m]
        for t in range(1,N+1): a[t]+=c[t%p]
    return a,phi(r)*len(prs),prs

def verify(r,N,H):
    powset={t**r for t in range(1,N+1) if t**r<=N}
    ss,g,ps=scores(r,N,H)
    false=[t for t in range(1,N+1) if t not in powset and ss[t]==g]
    for t in range(1,N+1):
        if any(r%p==0 and e%r for p,e in fact(t)):ss[t]=0
        if t in powset: assert ss[t]==g
    if r==8:assert 16 in false and ss[16]==0
    v,m=max((abs(ss[t]),t) for t in range(1,N+1) if t not in powset)
    assert v<g
    # 正加数表，尾为 0 的分支单独计，无需额外虚构的正落点。
    A=[a for a in range(N+1) if full(a,r)]
    # 所有核除数路径；检验精确命中一次或者零次。
    entries=[[] for t in range(N+1)]
    for d in range(1,N+1):
        if not all(r<e<2*r for p,e in fact(d)): continue
        for t in range(1,N//d+1):entries[t*d].append(ss[t])
    for t in range(1,N+1):
        assert sum(a==g for a in entries[t])==int(full(t,r))
    D=max(map(len,entries))
    b=1
    while 2*len(A)**r*D*v**(2*b)>=g**(2*b):b+=1
    den=g**(2*b)
    kernel=[den]+[sum(a**(2*b) for a in row) for row in entries[1:]]
    # 以移位或独立检验全部支撑；另核对若干完整有序重数，含素数和没有平方因子的靶。
    bits=1
    for i in range(r+1):
        z=0
        for a in A:z|=bits<<a
        bits=z&((1<<(N+1))-1)
    earlier={0:1}
    for i in range(r):
        new={}
        for s,v0 in earlier.items():
            for a in A:
                t=s+a
                if t>N:break
                new[t]=new.get(t,0)+v0
        earlier=new
    print('r',r,'N',N,'H',H,'primes',len(ps),'raw_trivial_nonpowers',len(false),false[:8],
          'worst',m,str(v)+'/'+str(g),'2b',2*b,'menu_max',D)
    pmax=max(t for t in range(N//2,N+1) if prime(t))
    tested=sorted({0,1,r+2,pmax,N-1,N,max(t for t in range(N+1) if not (bits>>t)&1)})
    AF=set(A)
    for n in tested:
        true=sum(v0 for t,v0 in earlier.items() if t<=n and n-t in AF)
        s=sum(v0*kernel[n-t] for t,v0 in earlier.items() if t<=n)
        assert (bits>>n)&1==int(true>0)
        assert 0<=2*(s-true*den)<den
        print(' n',n,'ordered',true,'excess %.3g'%((s-true*den)/den))
if __name__=='__main__':
    for r in [3,4,6,8]:
        verify(r,15000,1200)

