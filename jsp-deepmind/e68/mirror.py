"""V1–V4 有理平移与端点检查。只用整数、Fraction 与 ρ 的严格有理包围。"""
from math import factorial as A, gcd
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product

def d(n): return A(n)-1
def dl(n): return Q(n,d(n)*d(n+1))
def rat(u): return u-(u//1)
def end(q):
    n=2
    while A(n)%q:n+=1
    return n

@lru_cache(None)
def bounds(n,k):
    # ρ_n = (1+ρ_(n+1))/(n+1)
    a,b=Q(1,n+k+1),Q(1,n+k)
    for i in range(n+k,n,-1):
        a,b=(1+a)/i,(1+b)/i
    return a,b

def floor_r(n,t):
    k=0
    while True:
        a,b=bounds(n,k)
        x=(a+t)//1
        if t+b<=x+1:return x
        k=1+2*k
        assert k<=255

def lt_r(n,t):return floor_r(n,1-t)>=1 # ρ严格无理；t∈[0,1]
def Jmove(h): # J(X+h)−J(X)，平移量 h 有理
    N=end(h.denominator)
    return h/d(N)+sum(dl(i)*floor_r(i,A(i)*h) for i in range(2,N))

def Jrat(w):
    N=end(w.denominator)
    return w/d(N)+sum(dl(i)*((w*A(i))//1) for i in range(2,N))

def test_h(h):
    N=end(h.denominator); cost=Q(0)
    u=None; signed=Q(0); ok=True
    for i in range(2,N+1):
        y=A(i)*h; a=rat(y)
        if not lt_r(i,a) and not lt_r(i,1-a):
            cost+=dl(i)
        v=(y+Q(1,2))//1
        ep=v-i*u if i>2 else v
        if i>2 and abs(ep)>1:ok=False
        signed+=Q(ep,d(i))
        u=v
    assert (not cost)==ok
    r,l=Jmove(h),Jmove(-h)
    assert -(r+l)==cost
    if ok:assert r+h==signed
    return int(ok)

def test_endpoint(w):
    # h=X−w：F(X−h)=F(w)，F(X+h)=F(2X−w)。
    # 2ρ_n < 1，此时 {A_n h}=ρ_n 或 1−ρ_n 的边界由 floor 严格区分。
    N=end(w.denominator)
    plus, gap=Q(0),Q(0)
    for n in range(2,N):
        t=-A(n)*w
        a=rat(-t)
        # ⌊2ρ_n+t⌋，与两个 ρ_n 端点直接比
        k=t//1 + int(lt_r(n,(1-rat(t))/2))
        plus+=dl(n)*k
        if a and not lt_r(n,a/2):
            gap+=dl(n)
    plus-=w/d(N)
    assert -(plus+Jrat(w))==gap
    # 若 w 的阶乘展开各位 (i≥3) ≤2 则反射也不丢质量
    ok=all(0<=(w*A(i))//1-i*((w*A(i-1))//1)<=2 for i in range(3,N+1))
    assert ok==(gap==0)
    return int(ok)

if __name__=='__main__':
    pairs=[Q(a,b) for b in range(1,70) for a in range(b) if gcd(a,b)==1]
    print('h rational',len(pairs),'equal',sum(map(test_h,pairs)))
    print('h=X−w',len(pairs),'equal',sum(map(test_endpoint,pairs)))
    vals=set()
    for e in product((-1,0,1),repeat=7):
        h=sum(Q(x,A(i)) for i,x in enumerate(e,3))
        assert test_h(h)
        vals.add(Jmove(h)+h)
    print('ternary 7 unique',len(vals))
    for n in (5,10,20,50,100,200,500):
        pos,neg=[],[]
        for t in (Q(n,2),Q(1),Q(2,n)):
            h=t/A(n)
            r=Jmove(h)/h**2;l=-Jmove(-h)/h**2
            assert 0<r<=l
            pos.append('%9.6f'%r)
            neg.append('%12.6f'%l)
        print('n',n,'t=n/2,1,2/n pos',' '.join(pos),'neg',' '.join(neg))
    print('best |X−w| for 1≤den≤69; den J, den F')
    best=Q(1)
    for w in pairs:
        a,b=bounds(1,18)
        err=max(abs(w-a),abs(w-b))
        if err<best:
            best=err; j=Jrat(w)
            print(w,'%.7g'%err,j.denominator,(j+w).denominator)
