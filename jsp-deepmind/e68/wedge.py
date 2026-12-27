"""Wedge：原题阶乘幂的卷积格。所有影像阶和余数均用整数。"""
from bins import tables
from itertools import product
from fractions import Fraction as F
from math import gcd, log, prod
from random import Random

def eg(a,b):
    r,s=1,0
    u,v=0,1
    while b:
        q=a//b
        a,b=b,a-q*b
        r,s=s,r-q*s
        u,v=v,u-q*v
    return a,r,u

def index(C,M):
    # 列在 (Z/M)^b 生成的群，按第一坐标投影到循环群，
    # 再换到第一坐标的核。变换每一步在整数上行列式为 1。
    result=1
    while C[0]:
        z=C[0]
        for j in range(1,len(C)):
            a,b=z[0],C[j][0]
            if not b: continue
            g,r,u=eg(a,b)
            assert r*a+u*b==g and g==gcd(a,b)
            z,C[j]=([(r*x+u*y)%M for x,y in zip(z,C[j])],
                    [((a//g)*y-(b//g)*x)%M for x,y in zip(z,C[j])])
            assert C[j][0]==0
        order=M//gcd(M,z[0])
        result*=order
        C[0]=[order*u%M for u in z]
        assert C[0][0]==0
        C=[col[1:] for col in C]
    return result

def actual(m,s,B,trace=False):
    D,b=tables(m,s,B)
    M=D**B
    C=[[b[t-j]*D**(B-t+j)%M if t>j else 0 for t in range(1,B+1)] for j in range(B)]
    I=index([c[:] for c in C],M)
    h=((B+1)**2)//4
    assert (D**h)%I==0
    if trace:
        print('s, m, b =',s,m,B,' log I / log D =',round(log(I)/log(D),5),' upper =',h)
    return I==D**h

def brute():
    rng=Random(692)
    for B in range(1,5):
        for M in range(1,8):
            for j in range(4):
                C=[[rng.randrange(M) for _ in range(B)] for __ in range(B)]
                K={tuple(sum(a[i]*C[i][l] for i in range(B))%M for l in range(B))
                   for a in product(range(M),repeat=B)}
                assert len(K)==index(C,M)
    print('整群像与穷举交叉核对',B*M*4)
    n=eq=0
    for B in range(1,9):
        for m,s in [(1,9),(1,31),(2,32),(2,71),(3,98),(4,128)]:
            eq+=actual(m,s,B,s==128)
            n+=1
    print('真实整格',n,'等号',eq)
    for B in range(1,14):
        for D in [2,12,19,37]:
            # 只有中间时间非零的代数锐例，非原题
            c=(B+1)//2
            C=[[int(t-j==c)*D**(B-c) for t in range(1,B+1)] for j in range(B)]
            assert index(C,D**B)==D**(((B+1)**2)//4)
    print('中间项锐例',4*B)

def cell(m,s,T,c,W,U):
    L=3*T
    D,b=tables(m,s,L)
    q=[D**max(c-j,0) for j in range(T)]
    v=[]
    for t in range(1,L+1):
        N=D**max(t-c,0)
        C=[b[t-j]*D**(max(t-c,0)+max(c-j,0)-(t-j)) if j<t else 0 for j in range(T)]
        for j in range(min(t,T)): assert F(C[j],N)==q[j]*F(b[t-j],D**(t-j))
        size=min(W,N) if t<=T else sum(a*y for a,y in zip(U,C))*W//N+1
        v.append((N,C,size))
    card=prod(x+1 for x in U)
    K=prod(y[2] for y in v)
    if K>=card: return 0
    def classify(x):
        key=[]
        vals=[]
        for t,(N,C,size) in enumerate(v,1):
            u=sum(a*b for a,b in zip(x,C))
            vals.append(F(u,N))
            z=u%N if t<=T else u
            idx=z if t<=T and N<=W else z*W//N
            assert idx<size
            key.append(idx)
        return tuple(key),vals
    seen={}
    from math import comb
    if len(set(U))==1 and K<U[0]:
        points=([j]*T for j in range(K+1))
    else:
        points=product(*(range(i+1) for i in U))
    for x in points:
        k,u=classify(x)
        if k not in seen:
            seen[k]=x,u
            continue
        y,z=seen[k]
        diff=[q[j]*(x[j]-y[j]) for j in range(T)]
        assert any(diff)
        for t,(a,b0,(N,C,size)) in enumerate(zip(u,z,v),1):
            e=a-b0-(int(a)-int(b0) if t<=T else 0)
            assert W*abs(e)<1 and (N>W or e==0)
        h=next(h for h in range(T) if sum(d*comb(j,h) for j,d in enumerate(diff)))
        if len(set(U))==1 and K<U[0]:
            assert h==0 and all(diff)
            return (card,K,'h0',h,'active',sum(bool(t) for t in diff))
        return (card,K,diff)
    raise AssertionError
if __name__=='__main__':
    brute()
    samples=0
    for T in (2,3,4,5):
        for m in (1,2,3):
            for W in (3,4,5,6):
                s=32
                ans=cell(m,s,T,0,W,[2*W-1]*T)
                if ans:
                    samples+=1
                    if m==2 and W==5: print('真分箱同格',T,m,W,ans)
    print('真分箱同格组数',samples)

    successes=0
    for T in (6,7,8,9):
        for W in (2,3,4):
            ans=cell(2,48,T,1,W,[W**T+1]*T)
            if ans:
                successes+=1
                if W==3: print('全坐标，切口 1，T=',T,ans)
    print('全坐标带切口',successes)
