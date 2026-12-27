"""AA1 直接按有理值完全收集。所有比较转整数幂，不用浮点判断等式。"""
from groupsearch import atoms,test
from collections import defaultdict
from math import factorial as A, gcd,lcm,prod
from fractions import Fraction as F
from functools import cmp_to_key
from random import Random

def val(n,p):
    v=0
    while n%p==0:n//=p;v+=1
    return v

def max_atom(a):
    M=max(a)
    # 只在实际发现非整数非零项后停；更晚的截断不会再触及它。
    f=1
    while True:
        c=defaultdict(int)
        for n in atoms(M*f):
            for m,v in a.items():
                if m*f>=n and m%n:c[F(m,n)]+=v
        nz=[x for x in c if c[x]]
        if nz:
            x=max(nz)
            assert x>=F(1,f)
            return x,c[x]
        f*=2
        assert f<10000

def layers(p,J):
    # 比较 u_i=log A_i/d_i，选最前 J 圆；远端下界 (j!)^2 >= j^j。
    d=lambda i:val(A(i),p)
    def cmp(i,j):
        x=A(i)**d(j);y=A(j)**d(i)
        assert x!=y or i==j
        return (x>y)-(x<y)
    n=2*p+2*J
    while True:
        S=sorted(range(p,n),key=cmp_to_key(cmp))[:J]
        end=S[-1]
        if n**((p-1)*d(end))>A(end)**2:break
        n*=2
    r=[];den=1
    for i in S:
        r.extend([i]*d(i));den=lcm(den,d(i))
        h=[A(j)**(den//d(j)) for j in r]
        yield len(h),h,den

def check(B,M,a,r,h,den,p):
    # h_i = e^{den u_i}; 跨越一整圆一次。只用 B 的准确分数。
    W=prod(h); count=0
    for m in a:
        b=val(m,p)
        if b>=r:continue
        V=prod(h[r-1-b:r-1])
        assert m**den*B.denominator**den<=B.numerator**den*W*V or \
            m**den*prod(h[:r-1-b])*h[0]<=M**den
        count+=1
    if val(M,p)<r:
        assert M**den*h[-1]*B.denominator**den<=B.numerator**den*W**2
    return count

def nulls(M,f=1):
    piv=test(M,f,1)
    for m in range(1,M+1):
        if m in piv:continue
        sol={m:F(1)}
        for h,v in sorted(piv.items()):
            z=sum(z*sol.get(k,0) for k,z in v.items() if k!=h)
            if z:sol[h]=-F(z,v[h])
        den=lcm(*(v.denominator for v in sol.values()))
        yield {m:int(den*v) for m,v in sol.items()}

def trial():
    a0={1:1,2:-1,3:-1,12:1}
    print('4 terms:',a0,'max',max_atom(a0))
    rng=Random(680027)
    data=[a0]
    for M in (24,120,720,5040):
        for f in (1,2,4,5,6):
            for a in nulls(M,f):
                B=max_atom(a)[0];assert B<F(1,f)
                data.append(a)
    for _ in range(500):
        r=rng.randrange(1,15)
        data.append({rng.randrange(1,5000):rng.choice([-2,-1,1,2]) for _ in range(r)})
    circles=[(p,*z) for p in (2,3,5,7,11,17) for z in layers(p,6)]
    total=0;best=None
    for a in data:
        M=max(a)
        B,_=max_atom(a)
        best=min(B,best) if best else B
        for p,r,h,den in circles:
            total+=check(B,M,a,r,h,den,p)
    print('cases',len(data),'AA1 low valuations checked',total,'min B',best)
    # 反例：按 AA1 最强的 p=2 首圆 2 给 B>=M/2 只在 M 奇数成立
    assert max_atom(a0)[0] == F(1,6)
if __name__=='__main__':trial()
