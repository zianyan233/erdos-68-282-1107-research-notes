"""有限检验：测试固定形式在局部阈值模数下的原始可解性。无大数覆盖的推断。"""
from math import gcd
from sys import argv

def primes(m):
    ps=[]
    for p in range(2,m+1):
        if all(p%q for q in ps if q*q<=p):
            ps.append(p)
    return ps

def primepart(r,p):
    t=1
    while r%p==0:
        r//=p
        t*=p
    return t

def template(r,ps):
    if r & (r-1)==0:
        return [r-1,r+1,2*r-1]
    if r==6:
        return [5]
    if r==3*primepart(r,2) and r>3:
        return [r//3+1]
    for p in ps:
        if p>r: break
        if p==2 or r%p:continue
        a=primepart(r,p)
        if r==a*(p-1):
            return [a+1]
        if r*2==a*(p-1) and a>3:
            return [(a+1)//2]
    return []

def check(r,twists,p):
    P=primepart(r,p)
    q=(4*P if p==2 and P>1 else p*P)
    assert pow(p,r)>=q if P>1 else True
    U=set(pow(x,r,q) for x in range(1,p))
    B=(1<<q)-1
    R=0
    for b in [1]*(r+1-len(twists))+twists:
        if b%p==0: continue
        # 单位变量的系数 b^(r+1) 可吸收 b^r，故只需 b。
        A=R|1
        for u in U:
            d=u*b%q
            R|=((A<<d)&B)|(A>>(q-d))
        if R==B:return True,None
    L=B^R
    return False,(q,(L&-L).bit_length()-1)

def run(n):
    ps=primes(2*n+11)
    cnt=[0]*4
    calls=0
    for r in range(3,n+1):
        ts=template(r,ps); cnt[len(ts)]+=1
        misses=[]
        for p in ps:
            if p>2*r+11:break
            ok,w=check(r,ts,p);calls+=1
            if not ok: raise AssertionError((r,p,ts,w))
            if ts:
                ok0,w0=check(r,[],p)
                if not ok0:misses.append((p,*w0))
        assert bool(misses)==bool(ts), (r,ts,misses)
        if r<=80 or len(ts)==3:
            print('r',r,'twist bases',ts,'pure primitive misses (p,q,n)',misses)
    print('max_r',n,'templates by twist count',cnt,'checked (r,p)',calls)
if __name__=='__main__':run(int(argv[1]) if len(argv)>1 else 100)
