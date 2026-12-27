"""验证纯非零频率公式；Kronecker 替换，无数值卷积误差。"""
from math import isqrt, comb
import runpy
K=runpy.run_path('kummer-filters.py')
fact,full,prime=K['fact'],K['full'],K['prime']

def pack(v,b):
    # low-degree first
    return int.from_bytes(b''.join(x.to_bytes(b,'little') for x in v),'little')

def data(n,r):
    a=[x for x in range(n+1) if full(x,r)]
    l={}
    for x in a:
        d=1
        if x>0:
            for p,e in fact(x):
                if e%r:d*=p**(r+e%r)
        l[d]=l.get(d,0)+1
    assert sum(l.values())==len(a)
    return a,l

def sample(n,r,p):
    # U=p 1_A - sum_d L_d rho_d, Z = U^{*s}(n)/p^r.
    assert p>r*n and p%r==1 and prime(p)
    s=r+1
    a,l=data(n,r)
    L=len(a)
    U=[0]*p
    for x in a:U[x]=p
    roots=[pow(i,r,p) for i in range(p)]
    for d,c in l.items():
        for h in roots:U[h*d%p]-=c
    assert sum(U)==0
    m=-min(U); assert m>0
    b=1+((m*p)**s).bit_length()//8
    # Scalar shifts: add m everywhere and subtract the constant m^s p^(s-1) after convolution.
    G=pack([z+m for z in U],b)**s
    mask=(1<<(8*b))-1
    coeff=sum((G>>(8*b*(n+j*p)))&mask for j in range(s))-p**r*m**s
    # Independent roots-of-unity-free check by eliminating one variable repeatedly on small instances.
    if p<=300:
        h=U[:]
        for _ in range(r):
            h=[sum(x*h[(i-j)%p] for j,x in enumerate(U)) for i in range(p)]
        assert coeff==h[n]
    return coeff,p**r

def check(n,r,batch=12):
    a,l=data(n,r)
    L=len(a)
    r0=[1]+[0]*n
    for _ in range(r+1):
        r0=[sum(r0[i-x] for x in a if x<=i) for i in range(n+1)]
    ps=[p for p in range((r+1)*n+1,2*(r+1)*n+1) if p%r==1 and prime(p)]
    if batch and len(ps)>batch:ps=[ps[i*(len(ps)-1)//(batch-1)] for i in range(batch)]
    if not ps:return
    hz=[]
    for p in ps:
        nn,d=sample(n,r,p)
        hz.append(nn/d)
    pbar=sum(ps)/len(ps)
    zbar=sum(hz)/len(ps)
    near=(L**(r+1)+zbar)/pbar
    print('n',n,'r',r,'L',L,'primes',len(ps),'pbar',round(pbar,3),
          'Zbar/L^s','%.7f'%(zbar/L**(r+1)),'projected','%.6f'%near,
          'actual',r0[n],'diff','%.6f'%(near-r0[n]),flush=True)
if __name__=='__main__':
    for x,r in [(5,3),(7,3),(19,3),(23,4),(31,5),(41,4),(169,3),(101,4),(251,5),(487,3),
                (509,3),(701,3),(991,3),(997,3),(1237,4),(2039,3),(2041,3),(2053,3)]:
        check(x,r)

