"""X: 两种整系数基、递推、精确行列式、实尾有限段及 X4 高度交叉核验。"""
from math import factorial as A, comb
from fractions import Fraction as Q

def minus(u,v,c=1):return [x-c*y for x,y in zip(u,v)]
def bareiss(rows):
    m=[list(row) for row in rows]; d=1;sg=1
    for k in range(len(m)):
        i=next((i for i in range(k,len(m)) if m[i][k]),None)
        if i is None:return 0
        if i!=k:
            m[k],m[i]=m[i],m[k];sg=-sg
        for i in range(k+1,len(m)):
            for j in range(k+1,len(m)):
                z=m[i][j]*m[k][k]-m[i][k]*m[k][j]
                assert z%d==0
                m[i][j]=z//d
        d=m[k][k]
    return sg*d

def W(r,s,x):
    if x<=r:return (-1)**s*A(s)*comb(r+s-x,s)
    return A(s)*comb(x-r-1,s)
def monomial(k,r,s,l):
    # method I: direct reduction by D_k
    p=[0]*l+[1]
    for a in range(r+1,r+s+1):p=minus([0]+p,p+[0],a)
    while len(p)>k:
        v=p.pop()
        m=len(p)-k
        for i in range(m+1):p[i]+=v*comb(m,i)
    return p+[0]*(k-len(p))

def block(k,r,s):
    # method II: advance in ((X)_a)^k (X−a)^l
    p=[1]
    for j in range(1,s+1):
        p=minus([0]+p,[(r+j-i//k)*q for i,q in enumerate(p)]+[0])
    return [sum(p[l::k]) for l in range(k)]

def row(k,r,t,s,l):
    y=sum((A(r)//A(m))**k*W(r,s,m)*m**l for m in range(r+1))
    assert y%A(t)==0
    return monomial(k,r,s,l)+[-y//A(t)]
def test(k,r,t):
    mat=[row(k,r,t,t+j,0) for j in range(k+1)]
    mat2=[mat[0]]+[row(k,r,t,t+1,l) for l in range(k)]
    for j,v in enumerate(mat):
        assert v[:-1]==block(k,r,t+j)
        assert sum(map(abs,v[:-1]))<=A(r+t+j+1)//A(r+1)
    assert bareiss(mat)==bareiss(mat2)==(-1)**(k*t)
    # k by k minor is a normalized factorial difference
    diff=sum((-1)**(t-j)*comb(t,j)*(A(r+j)//A(r))**k for j in range(t+1))
    assert bareiss([v[:-1] for v in mat[:-1]])==(-1)**(k*t)*diff
    for j,v in enumerate(mat2):
        assert sum(map(abs,v[:-1]))<=A(r+t+3)//A(r+2)
        s,l=(t,0) if j==0 else (t+1,j-1)
        a=sum(Q(m**l*W(r,s,m),A(m)**k) for m in range(r+s+1,r+s+10))
        assert 0<a<3*Q(A(t),A(r+t+1)**k)
    new=[mat2[1]]+[minus(mat2[j+1],mat2[j],r+t+2) for j in range(1,k)]
    new.append(minus(minus(mat2[1],mat2[0],-t-1),mat2[k],r+t+2))
    for j,v in enumerate(new):
        s,l=(t+1,0) if j==0 else (t+2,j-1)
        assert v==row(k,r,t,s,l)
    return True

if __name__=='__main__':
    print('frames',sum(test(k,r,t) for k in range(1,10) for r in (0,1,2,4,8,13)
                       for t in (0,1,2,3,5,10,k*r)))
    for k in (1,2,4,10,20,40):
        r=k+4;t=k*r
        B=A(r+t+1)*(A(r+2)**(k-1))//(6*k*A(k)*A(t)*((r+t+2)*(r+t+3))**(k-1))
        print(k,r,t,'H* bits', (A(r+t+3)//A(r+2)).bit_length(), 'B bits',B.bit_length())
