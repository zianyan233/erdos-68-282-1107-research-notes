"""原题成对对称坐标：独立整数检查，不做浮点等式。"""
from math import factorial
from fractions import Fraction as Q
from itertools import product
from random import Random
from functools import lru_cache
rng=Random(6800086)
def plus(*args):
    p={}
    for a in args:
        for t,v in a.items():
            p[t]=p.get(t,0)+v
    return {t:v for t,v in p.items() if v}
def scale(a,k):
    return {t:v*k for t,v in a.items() if v*k}
def times(a,b):
    p={}
    for (i,j),u in a.items():
        for (k,l),v in b.items():
            if i+k<=H and j+l<=M:
                p[i+k,j+l]=p.get((i+k,j+l),0)+u*v
    return {t:v for t,v in p.items() if v}
def power(a,j):
    p={(0,0):1}
    for _ in range(j):
        p=times(p,a)
    return p
# Newton 恒等式 (∑ p_d z^d)(1−∑ u_t z^t)=∑ t u_t z^t
def block(b,letters):
    u=[{} for _ in range(b+1)]
    for i,t in letters:
        assert 1<=t<b and t>=i+1
        for j,sign in [(t,-1),(t+1,1)]:
            u[j]=plus(u[j],{(1,i):sign},({(1,i+1):-sign} if i<M else {}))
    p=[{}]
    for d in range(1,b*H+1):
        p.append(plus(*([scale(u[d],d)] if d<=b else []),
                      *(times(u[j],p[d-j]) for j in range(1,min(b,d)+1))))
    # 用幂和重算有序互异坐标的乘积之和，非直接调用 elementary 函数展开。
    @lru_cache(None)
    def ordered(parts):
        if not parts: return {(0,0):1}
        x=parts[-1]
        if len(parts)>b or sum(parts)>b*H: return {}
        return plus(times(p[x],ordered(parts[:-1])),
           *(scale(ordered(tuple(sorted(parts[:j]+(parts[j]+x,)+parts[j+1:-1]))),-1)
             for j in range(len(parts)-1)))
    for i in range(1,b+1):
        assert ordered((1,)*i)==scale(u[i],factorial(i)*(-1)**(i-1))
    return plus(*p[1:]),ordered
# 直接独立验证实际低项 P(F) 展开，而非只检查变换后 B。
cnt=zero=0
for M in range(1,10):
  for H in range(1,8):
    for trial in range(4):
        b=M+3
        choices=[[],[]]
        for i in range(M+1):
            j=rng.randrange(2)
            choices[j].append((i,rng.choice([i+1,i+2])))
        (f,o),(g,p)=[block(b,a) for a in choices]
        assert plus(f,g)=={(1,0):1}
        # 每个 X 次数成本 1，阶数 M 以内。对 P 的纯 Y^H 其余贡献代 z=1 皆为零。
        c=rng.choice([-3,-1,1,4])
        a=scale(power(plus(f,g),H),c)
        for _ in range(15):
            d=rng.randint(1,M)
            parts=[[],[]]
            while d:
                k=rng.randint(1,d)
                d-=k
                parts[rng.randrange(2)].append(k)
            t=times(o(tuple(parts[0])),p(tuple(parts[1])))
            z=times(t,power(plus(f,g),rng.randint(0,H+1)))
            a=plus(a,scale(z,rng.randrange(-10,11)))
        assert sum(a.get((H,i),0) for i in range(M+1))==c
        cnt+=1
        zero+=a.get((H,0),0)==0
print("望远镜整数核对",cnt,"例，零次项为零",zero)
s=sum((Q(1,factorial(j)-1) for j in range(2,41)),Q())
upper=s+Q(2,factorial(41))
assert 1<s<upper<Q(4,3)
print("大 h 边界直接核对，3(S-1)<",float(3*(upper-1))+1e-14)
# 最短无效窗口：取 m=M，恰少一个字母。
for M in range(1,31):
    H=1
    v={i:1 for i in range(1,M+1)}
    # Y - V_1 - ... - V_M：非零纯项，代入后精确为零
    t=plus(*[{(1,i-1):1,(1,i):-1} for i in v])
    assert t=={(1,0):1,(1,M):-1}
print("缺末字母反例",30)
