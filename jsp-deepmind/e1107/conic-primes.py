"""BJ 固定 e=f=1。对已知 m 缺口，寻找 mp³ 的正四项，并生成 Lucas 素性树。"""
from pathlib import Path
from math import gcd,isqrt
from functools import lru_cache
from itertools import count
import json
def sieve(y):
    t=bytearray([1])*(y+1)
    for p in range(2,isqrt(y)+1):
        if t[p]: t[p*p::p]=bytes((y-p*p)//p+1)
    return [j for j in range(2,y+1) if t[j]]
small=sieve(20000)
# 快筛不作为证明；余下每个素数都保存完整递归 Lucas 证据。
@lru_cache(None)
def quick(n):
    if n<200: return n in small[:50]
    if any(n%p==0 for p in small[:25]): return False
    r=n-1; s=0
    while r%2==0: r//=2; s+=1
    for a in (2,3,5,7,11):
        x=pow(a,r,n)
        if x in (1,n-1): continue
        for _ in range(1,s):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True
proof={}
@lru_cache(None)
def prove(n):
    if not quick(n): return False
    if n==2: proof[n]=(1,[]); return True
    u=n-1; fac=[]
    for p in small:
        while u%p==0: fac.append(p); u//=p
        if p*p>u:break
    if u>1:fac.append(u)
    if not all(prove(q) for q in set(fac)):return False
    for a in range(2,200):
        if pow(a,n-1,n)==1 and all(pow(a,(n-1)//q,n)!=1 for q in set(fac)):
            proof[n]=(a,fac)
            return True
    return False
def params(m):
    a=1 if m%3==2 else -1; b=m-a
    assert b>=4 and b%3
    # λ=e/f=1。在 V=W 的实方向附近取有理比 s/r。
    # 3s²-3bm·s + (bm/2)(4b+2a-3) = 0
    D=(3*b*m)**2-6*b*m*(4*b+2*a-3)
    assert D>0
    # 在 2 处取 w 的奇根，c 的二进阶与 3(2s-bm) 同阶。
    mod=b; root=2*m-1
    def w(s): return 3*s*(s-2*m+1)+b*m*(b+2*a)
    h=1
    if b%2==0:
        for i in range(100):
            if w(root)%(2*mod): root+=mod
            mod*=2
            assert w(root)%mod==0
            z=2*root-b*m
            if z and mod%(b*(z&-z))==0:
                h=z&-z;break
        else:raise AssertionError
    mod=b*h; root%=mod; c=3*h
    assert w(root)%mod==0
    return a,b,c,D,mod,root
def conic(m):
    a,b,c,D,mod,root=params(m)
    for r in range(1,20000000):
        if gcd(r,b)!=1:continue
        # 取最接近实扇区中心的模类
        v=(3*b*m*r+a*isqrt(D*r*r))//6
        s=v+(root*r-v+mod//2)%mod-mod//2
        if gcd(r,s)!=1:continue
        H=3*s*s-3*(2*b-1)*s*r+b*m*(b-a)*r*r
        C=3*a*(2*s-b*m*r); K=r*C; V=s*C; S=a*H+b*K
        x,y,z,w=S-V,K+V-S,S-K,H-K
        assert x**3+y**3+z**3+b*w**3==m*H**3
        if min(x,y,z,w)<=0:continue
        assert all(v%c==0 for v in (H,x,y,z)) and w%(b*c)==0
        p=H//c
        if p<=m or not prove(p):continue
        x,y,z,t=x//c,y//c,z//c,w//(c*b)
        assert x**3+y**3+z**3+b**4*t**3==m*p**3
        return (m,b,p,c,x,y,z,t,a,1,1,s,r)
    raise ValueError(m)
def generate():
    gaps=list(map(int,Path('cubic-1e9.log').read_text().split('four_misses:')[1].splitlines()[0].split()))
    found=[]
    for m in gaps:
        row=conic(m); found.append(row)
        print('m b p c x y z t a e f s r:',*row,flush=True)
    used=set()
    def mark(p):
        if p in used:return
        used.add(p)
        for q in proof[p][1]:mark(q)
    for row in found: mark(row[2])
    data=dict(rows=found,primes={p:proof[p] for p in sorted(used)})
    Path('conic-cert.json').write_text(json.dumps(data,indent=1)+'\n')
    print('success',len(found),'Lucas nodes',len(used),'max p',max(u[2] for u in found))
if __name__=='__main__':generate()
