"""AO 商超过 H^(5/3) 的盲测及素数平移核；只用整数；不枚举分解 H^5 m。"""
from math import isqrt, gcd
import runpy, hashlib
if not __debug__:
    raise SystemExit('禁止 -O')
ai=runpy.run_path('free-fifth.py')
cr,verify=ai['cr'],ai['verify']

def sieve(n):
    a=bytearray(b'\x01')*(n+1)
    a[0]=a[1]=0
    for i in range(2,isqrt(n)+1):
        if a[i]:
            a[i*i::i]=b'\0'*((n-i*i)//i+1)
    return [i for i in range(11,n+1,6) if a[i]]

def root(v,p):
    # Euler逆指数，包含模 p 的根信息
    return pow(v,pow(3,-1,p**4*(p-1)),p**5)

def shiftcheck():
    count,zeros=0,0
    for p in sieve(200):
        a,b=7,3
        q=p**5
        slopes=[0,1,7,8]
        for n in range(p):
            vs=[a*(n+s)+b for s in slopes]
            if any(v%p==0 for v in vs):
                continue
            us=[root(v,p) for v in vs]
            du=[a*pow(3*u*u,-1,q)%q for u in us]
            e=[1,-1,-1,1]
            for v,u,d in zip(vs,us,du):
                for t in (1,2,p-1):
                    z=(u+t*p**4*d)%q
                    assert z**3%q==(v+a*p**4*t)%q
                    assert z==root(v+a*p**4*t,p)
                    count+=1
            d=sum(x*y for x,y in zip(e,du))%p
            if d==0:zeros+=1
            else:assert len({t*d%p for t in range(p)})==p
    print("根平移校验数",count,"四点导数零类总数",zeros,flush=True)

def blind():
    j,F,S,g=1,980,720,15
    w=g**6
    B=w*S
    H=720*(2**231)
    M=16*cr(H**5)
    m=M+(1-M)%B
    assert H**5<m**3 and m<H**2 and gcd(m,30)==1 and H%S==0
    # 预置整个小窗；A=Q=1，在真实 u 区间直接找模 d^5 立方根。
    upper=M+M//100000
    assert M<=m<=upper
    cap=cr(isqrt(M//(w*H*(F+S))))
    print("H",H,"m",m,"Dmax",cap,"B",B,flush=True)
    primes=sieve(cap)
    count=0
    tails=set()
    checksum=hashlib.sha256()
    first=None
    for d in primes:
        if d<cap*3//4 or m%d==0:continue
        count+=1
        k=H*d
        q=d**5
        l=(isqrt(5*k*k)-k)//4
        C=w*q*(F*k+S*(l+1))
        L=B*q*(k//40)
        assert upper-C-L<=M-C
        lo=cr(upper-C-L-1)+1
        hi=cr(M-C)
        assert hi>=lo>0
        u=root(m,d)
        t=u+q*((1-u)*pow(q,-1,B)%B)
        t+=((hi-t)//(q*B))*(q*B)
        if t<lo:continue
        assert t%B==1 and (t**3-m)%q==0 and (m-C-t**3)%(B*q)==0
        v=l+1+(m-C-t**3)//(B*q)
        assert 1<=v-l<=1+k//40 and 10*(v-l)<=k
        x=4*v*v+2*k*v-k*k
        y=9*k*k+6*k*v-4*v*v
        z=4*k*k-4*k*v-4*v*v
        cert=verify((H,m,1,g,1,t,x,y,z))
        tails.add(t)
        print("命中",d,t,v,cert)
        if first is None:first=(d,t,v,cert)
        checksum.update(cert['sha256_of_hex'].encode())
    print("所试素数",count,"不同尾项",len(tails),"合并摘要",checksum.hexdigest())
    print('第一个 (d,t,v,摘要)',first)
    assert len(tails)>0

if __name__=='__main__':
    shiftcheck()
    blind()
