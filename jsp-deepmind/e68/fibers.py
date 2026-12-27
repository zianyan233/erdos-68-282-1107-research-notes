"""独立枚举整系数的射线卷积，不以浮点代替单位根。"""
from collections import defaultdict
from math import factorial, gcd, lcm, prod
from itertools import product
from random import Random
rng=Random(680026)
def hom(d,r):
    if r==1:
        yield (d,); return
    for a in range(d+1):
        for v in hom(d-a,r-1):yield (a,)+v
def pf(P,b):
    return sum(P.get(b[:i]+(t,)+b[i+1:],0) for i,u in enumerate(b) for t in range(u))
def divpoly(f,g):
    v=[0]*max(1,len(f)-len(g)+1); h=f[:];assert g[-1]==1
    for i in range(len(f)-len(g),-1,-1):
        v[i]=h[i+len(g)-1]
        for j,a in enumerate(g):h[i+j]-=a*v[i]
    return v,h
phi={}
nc=tot=0
for r in range(1,9):
    f=[-1]+[0]*(r-1)+[1]
    for d in range(1,r):
        if r%d==0:
            f,h=divpoly(f,phi[d]);assert not any(h)
    phi[r]=f
    base=[b for d in range(r) for b in hom(d,r)]
    layer=list(hom(r,r))
    for rep in range(9):
        P={a:rng.randrange(-5,6) for a in base}
        v=[0]*r;mass=0;pay=0
        n=r+2
        for b in layer:
            z=pf(P,b);mass+=abs(z)
            j=sum(i*u for i,u in enumerate(b))%r; v[j]+=z
            B=prod(factorial(n+i)**u for i,u in enumerate(b))
            up=factorial(n+r-1)**r;low=factorial(n)**r
            assert B%low==up%B==0
            pay+=abs(z)*(up//B)
        v[0]-=r*P[(0,)*r]
        assert not any(divpoly(v,phi[r])[1])
        assert pay>=mass>=r*abs(P[(0,)*r])
        nc+=1;tot+=len(layer)
print('Z7 integer cyclotomic division r=1..8, cases, monomials',nc,tot)
def allzero(P):
    r=len(next(iter(P)))
    for j in range(r):
        fs=defaultdict(int)
        for b,z in P.items():fs[b[:j]+b[j+1:]]+=z
        if any(fs.values()):return False
    return True
checks=hits=0
for r,h in [(1,4),(2,2),(3,1)]:
    box=list(product(range(h+1),repeat=r))
    for a in product((-1,0,1),repeat=len(box)):
        if not any(a):continue
        P=dict(zip(box,a));checks+=1
        if allzero(P):
            hits+=1;t=[sum(b) for b,z in P.items() if z]
            assert max(t)-min(t)>=r
print('Z3 exhaustive boxes; checked, all zero fibers',checks,hits)
# P(0)=0 时 Z7 不能去掉常数项因子。P=X^r_0 使该层恒零。
for r in range(1,10):
    assert not any(pf({(r,)+(0,)*(r-1):1},b) for b in hom(r,r))
print('P(0)=0: zero r-th layer r=1..9')
# 更强：原始全余差相同 m 可使 D 任意大，取 P=Q? 取 Q=0，P=X_2^k，D=2^k。
print('fixed m=1: P=X_2^k,D=2^k,Q=0,C=S<2 regardless of k')
# 求值后不同幂积的确会相消，4!=2!^2 3!
assert factorial(4)==factorial(2)**2*factorial(3)
print('distinct monomials same evaluation: X4=X2^2 X3')
