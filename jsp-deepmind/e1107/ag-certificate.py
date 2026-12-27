"""AG 的有理数证书。只用 Python 标准库，无浮点运算、随机数或网络。
中文论证见 SixFull.md。用 python3 -B ag-certificate.py 运行（禁止 -O）。
"""
from fractions import Fraction as R
from math import prod, isqrt, factorial
from itertools import product
from functools import cache
from collections import Counter

if not __debug__:
    raise SystemExit("请启用 assert")
A = (2, 3, 5, 7, 13)
B = 97
EXP = (0, 4, 5)
Q = 10**18
H = 10**24
D = (1, R(3, 4), R(1, 2), R(2, 3), 1)
b = {p: R(c) for p, c in zip(A, D)}
P = [p for p in range(2, 1001) if all(p % t for t in range(2, isqrt(p)+1))]

def root(x, m):
    """x>=0，返回夹住 x^(1/m) 的相邻 H 分之一格点。"""
    n = x * H**m
    a, c = 0, H
    while c**m <= n:
        c *= 2
    while a+1 < c:
        mid = (a+c)//2
        if mid**m <= n:
            a = mid
        else:
            c = mid
    assert a**m <= n < c**m
    return R(a,H),R(c,H)

@cache
def iv(p,v):
    if p>B and v:
        return R(0),R(0)
    return root(R(1,p**v),3) if v else (R(1),R(1))

def w(p,side,j):
    z = R(2 if p in (2,3) else 1)
    return z**j * (1-R(1,p))+R(1,p)+b.get(p,1)**j * sum(iv(p,e)[side] for e in (4,5))

def up(x,k=7):
    return -((-x*10**k)//1)

def diagonal():
    # Gamma(4/3) = int_{0}^inf exp(-x^3) dx. 在 [0,2] 用奇数阶 Taylor 下界。
    g = sum(R((-1)**t*2**(3*t+1), factorial(t)*(3*t+1)) for t in range(32))
    assert g > R(892,1000)
    val = 6*(prod(w(p,1,2)/w(p,0,1)**2 for p in P if p<=B)/g)**3
    print("10^7 × 对角上界，向上取整:",up(val),flush=True)
    assert val < R(3,10)

def tail():
    # B 外小于等于 1000 的素数也必须包含（仅 v=0）。
    U = R(1)
    for p in P:
        if p in A:
            continue
        m = root(R(22,p**3),6)[1] if p%3==1 else R(0)
        def t(j):
            if j<=0:
                return R(1)
            h,r = divmod(j-1,3)
            return (m if r==0 else R(1,p))/p**h
        def T(j):
            return sum(iv(p,v)[1]*t(j-v) for v in EXP)/w(p,0,1)
        h = 1+sum((p-1)*p**(j-1)*T(j)**6/(1 if j<6 else 1-R(1,p**3)) for j in range(1,9))
        U *= R(up(h,14),10**14)
    # p>1000：单位项第 1 层及其重复 <= 22.01/p² (p=1 mod 6)；
    # 其余两层及其重复 <= 2/p³。按步 6 和步 1 从 994,1000 积分。
    L = R(2201,100*6*994)+R(1,1000**2)
    U /= 1-L
    print("10^7 × 其余各素数乘积上界，向上取整:",up(U),flush=True)
    assert U < R(1215,1000)

def atan(x):
    a = sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(26))
    return a,a+x**53/53
piLo = 16*atan(R(1,5))[0]-4*atan(R(1,239))[1]
piHi = 16*atan(R(1,5))[1]-4*atan(R(1,239))[0]
assert 0 < piHi-piLo < R(1,H)

@cache
def cosine(m,r):
    """cos(2 pi r/m) 的误差 < 4/H，0<=r<m，作对称折返。"""
    assert 0<=r<m
    x = 2*piLo*min(r,m-r)/m
    assert x < 4
    j = (x*H)//1
    # x 取 H 格点，再用 Taylor 到 51 次
    assert 4**52*H < factorial(52)
    y = R(j,H)
    a = sum((-1)**s*y**(2*s)/factorial(2*s) for s in range(26))
    return R((a*H)//1,H)

@cache
def g(p,a):
    m = 9 if p==3 else p
    return sum(cosine(m,(a*x**3)%m) for x in range(m))/m

def F(p,s,a):
    if s<=0:
        return R(1)
    j,l = divmod(s-1,3)
    if p==3:
        return (R(0),g(p,a),R(1,p))[l]/p**j
    return (g(p,a),R(1,p),R(1,p))[l]/p**j

@cache
def grid(p,s,v,a):
    val=F(p,s-v,a)
    if not v and p in (2,3):
        val=2*val-F(p,s-3,a)/p
    if v:
        val*=iv(p,v)[0]*b[p]
    val/=w(p,0,1)
    ans=(val*Q)//1
    assert type(ans) is int and abs(ans)<=Q+2
    return ans

def rows(p):
    # 每行相同的指数系数向量去重。所有频率层 m=0..8，>=6 含无穷几何余项。
    m = 9 if p==3 else p
    vals = list(product(EXP,repeat=len(A)))
    data = [(k[A.index(p)],prod(r**v for r,v in zip(A,k) if r!=p)%m) for k in vals]
    U = [a for a in range(m) if a%p]
    rows=Counter()
    for j in range(9):
        mult=R(1 if not j else (p-1)*p**(j-1),len(U))
        if j>=6:
            mult/=1-R(1,p**3)
        for a in U:
            row=tuple(grid(p,j,v,a*u%m) for v,u in data)
            rows[row]+=mult
    # 各行权同分母
    den=prod(set(x.denominator for x in rows.values()))
    return den,[(r,int(a*den)) for r,a in rows.items()]

def core():
    data=[rows(p) for p in A]
    rs=sorted([r for _,r in data],key=len)
    print("各小素数组合并行数（从少到多）：",list(map(len,rs)),flush=True)
    den=prod(x for x,_ in data)
    def integrate(i,c):
        if i==len(rs)-1:
            return sum(wt*sum(map(int.__mul__, c,r))**6 for r,wt in rs[i])
        return sum(wt*integrate(i+1,[x*y for x,y in zip(c,r)]) for r,wt in rs[i])
    num=integrate(0,[1]*3**len(A))
    norm6=R(num,den*Q**(6*len(A)))
    e=prod(sum([R(1)]+[R((p-1)*p**(j-1))/(1 if j<6 else 1-R(1,p**3)) for j in range(1,9)]) for p in A)
    # grid 因子误差 < 2/Q，五因子伸缩求和后均匀误差 < 3000/Q。
    assert e < 100000**6
    t = root(norm6,6)[1]+R(3000*100000,Q)
    print("10^7 × 小组混合六矩上界，向上取整:",up(t**6),flush=True)
    assert t**6<R(136,100)

if __name__=="__main__":
    diagonal()
    tail()
    core()
    assert R(136,100)*R(1215,1000)+R(3,10)<R(100,51)
    print("AG 数值部分通过：给定所述渐近式，三项下密度 > 51/100。")
