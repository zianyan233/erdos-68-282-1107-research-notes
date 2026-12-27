"""真阶乘支付和对称抽取。仅用整数；按有无激活变量直接计算几何级数幂。"""
from math import factorial, comb
from random import Random
rng=Random(68)

def probe(L,P):
    # 每一行 (c,j,inds) 表示 c Y^j 乘上由重复指标指定的 X 单项式。
    A=[[0]*(L+1) for _ in range(1<<L)]
    for c,j,I in P:
        d=len(I)
        B=sum(1<<i for i in set(I))
        for m,R in enumerate(A):
            if B&m!=B: continue
            if not j: R[d]+=c; continue
            v=c*bin(m).count('1')**j
            for k in range(d+j,L+1):
                R[k]+=v*comb(k-d-1,j-1)
    return A

def ranktest(L,h,P,A):
    # q 抽样后的整值插值：L! [q^h] 各项，再乘 (1-z)^h，取 z=1。
    C=[[0]*(L+1) for _ in range(L+1)]
    for m,row in enumerate(A):
        q=bin(m).count('1')
        for i,x in enumerate(row): C[q][i]+=x
    W=[]
    for q in range(L+1):
        b=[1]
        for j in range(L+1):
            if q==j: continue
            b=[-j*x+y for x,y in zip(b+[0],[0]+b)]
        W.append(b[h]*(-1)**(L-q))
    Z=[sum(W[q]*C[q][i] for q in range(L+1)) for i in range(L+1)]
    hit=sum(Z[i]*(-1)**k*comb(h,k) for k in range(h+1) for i in range(L+1-k))
    target=sum(c for c,j,I in P if j==h and not I)*factorial(L)
    assert hit==target!=0
    return min(i for row in A for i,v in enumerate(row) if v)

def trial():
    N=0
    for L in range(1,10):
        for h in range(1,L+1):
            r=L-h
            for t in range(12):
                n=rng.randrange(2,15)
                P=[(7,h,())]
                D=factorial(n)**r
                for _ in range(25):
                    I=tuple(rng.randrange(L) for __ in range(rng.randrange(r+1)))
                    j=rng.randrange(3*L+2)
                    if not I and j==h: continue
                    w=1
                    for i in I: w*=factorial(n+i)
                    if D%w: continue
                    P.append((rng.randrange(-9,10),j,I))
                assert D%factorial(n)**(r+1)
                ranktest(L,h,P,probe(L,P)); N+=1
    print('factorial-lift cases',N)
    # 阈值取等号的对角线临界例子：P=Y^h−截去 F^h 的 0..h+r−1 项
    # 对 h+r−1>r 此写法不合法，改用 (Y−F_{≤b})^h，b=1，使 X 次数正好 r=h。
    for h in range(1,4):
        L=2*h
        P=[(1,0,())]
        for _ in range(h):
            P=[(c*v,j+k,I+J) for c,j,I in P for v,k,J in [(1,1,())]+[(-1,0,(i,)) for i in range(L)]]
        assert ranktest(L,h,P,probe(L,P))==L
    print('sharp degree for total-X bound r=h=1,2,3')
    # 只激活全部变量会漏项
    L=5
    P=[(1,1,()),(-1,1,(0,)),(-L,0,(0,))]
    Z=probe(L,P)
    assert not any(Z[-1]) and ranktest(L,1,P,Z)==1
    print('full diagonal vanishes but a proper subset has order 1, L=5')

if __name__=='__main__':
    trial()
