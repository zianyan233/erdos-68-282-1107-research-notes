"""M: 真实阶乘幂对数分箱与整数卷积。使用逐个素数的最小底，不以浮点判定。"""
from math import factorial as fac, prod, comb
from fractions import Fraction as F
from itertools import product
from collections import Counter

def tables(m,s,L):
    # X=2^s，保留 X^(t-1)<A_n^k<=X^t，n>m。
    factors=Counter(); root=Counter()
    atoms=[[] for _ in range(L+1)]
    n=1;A=1
    while True:
        n+=1;A*=n
        if A>1<<(s*L):break
        z=n
        for p in range(2,n+1):
            if z==1:break
            while z%p==0:
                factors[p]+=1; z//=p
        if n<=m:continue
        v=A;k=1
        while v<=1<<(s*L):
            t=((v-1).bit_length()+s-1)//s
            atoms[t].append(v)
            for p,e in factors.items():
                root[p]=max(root[p],(k*e+t-1)//t)
            v*=A;k+=1
    D=prod(p**e for p,e in root.items())
    b=[sum(D**t//v for v in row) for t,row in enumerate(atoms)]
    for t,row in enumerate(atoms):
        assert all(D**t%v==0 for v in row)
        assert F(b[t],D**t)==sum((F(1,v) for v in row),F(0))
    return D,b

def verify(D,b,a,strict=True):
    T=len(a)-1;L=len(b)-1
    q=[u*D**(T-j) for j,u in enumerate(a)]
    u=[sum(q[j]*F(b[t-j],D**(t-j)) for j in range(T+1) if 0<=t-j<=L) for t in range(T+L+1)]
    assert all(v.denominator==1 for v in u[:T+1])
    for l in range(1,T+1):
        assert D**l*u[T+l]==sum(a[j]*b[T+l-j] for j in range(T+1))
    for h in range(T+1):
        M=sum(comb(j,h)*v for j,v in enumerate(q))
        if M:break
    else:raise ArithmeticError
    z=sum(comb(t,h)*v for t,v in enumerate(u[:T+1]))
    spill=sum(comb(t,h)*u[t] for t in range(T+1,T+L+1))
    assert z.denominator==1 and M*sum(F(v,D**i) for i,v in enumerate(b))==z+spill
    if strict:assert M
    return h,M,z,spill,u

def collide(D,b,T,U,theta):
    caps=[sum(U[j]*b[T+l-j] for j in range(T+1)) for l in range(1,T+1)]
    assert prod(c//w+1 for c,w in zip(caps,theta))<prod(1+x for x in U)
    atlas={}
    for v in product(*(range(x+1) for x in U)):
        key=tuple(sum(v[j]*b[T+l-j] for j in range(T+1))//theta[l-1] for l in range(1,T+1))
        if key in atlas:
            a=[u-w for u,w in zip(v,atlas[key])]
            h,M,z,spill,coeff=verify(D,b,a)
            assert all(abs(D**l*coeff[T+l])<theta[l-1] for l in range(1,T+1))
            return a,h,M,z,spill
        atlas[key]=v
    raise AssertionError('pigeonhole')

def overreach():
    # T 任意，f_t=(D−1)/D^t，删去第 n 项的 D^(-n) 加到下一项，F(1)=1。
    for T,D in product((1,3,10,24),(3,7,32,1024)):
        n=2*T+3
        b=[0]+[D-1]*(n+4);b[n]-=1;b[n+1]+=D
        a=[0]*(T-1)+[1,-1]
        h,M,z,spill,u=verify(D,b,a)
        assert M==z==D-1 and h==0
        assert all(u[j]==0 for j in range(T+1,2*T+1))
        v=u[T+1:T+n+2]
        assert sum(v)==0 and sum(abs(y) for y in v)>0
    print('signed countermodel verified on 16 pairs')

def check():
    tested=0; positive_deg=0; atZero=0
    for T in range(1,6):
        for m,s in [(1,4),(2,10),(3,12),(4,16),(9,34),(12,48)]:
            D,b=tables(m,s,2*T)
            for a in product((-1,0,1),repeat=T+1):
                if not any(a):continue
                h,M,z,spill,u=verify(D,b,a)
                tested+=1
                positive_deg+=h>0;atZero+=spill==0
            a=[0]*(T-1)+[1,-D]
            assert verify(D,b,a)[0]==1
            if T>=2:
                a=[0]*(T-2)+[1,-2*D,D*D]
                assert verify(D,b,a)[0]==2
    print('finite identities',tested,'tiny alphabet h>0',positive_deg,'zero spills',atZero,'extra double roots tested')
    for m,s,T in [(1,1,2),(1,1,3),(2,3,2),(1,1,4),(1,1,6),(1,2,3)]:
        D,b=tables(m,s,2*T)
        j=1
        while j**T <= 2*sum(b[1:T+2]):j*=2
        U=[j]*(T+1)
        theta=[1]+[sum(U[z]*b[T+l-z] for z in range(T+1))+1 for l in range(2,T+1)]
        a,h,M,z,spill=collide(D,b,T,U,theta)
        assert sum(x!=0 for x in a)>=2
        print('exact first cancellation',m,s,T,'D',D,'a',a,'h',h,'M',M)
    overreach()
if __name__=='__main__':check()
