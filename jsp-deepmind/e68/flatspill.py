"""反查平坦 jet 投影：有限有理模型的强制回流与错误尾界。"""
from fractions import Fraction as F
from math import factorial,comb
def flat(t,m):
    # t>m, z^(t-m)*sum_{l=0}^m binom(t-m+l-1,l)(1-z)^l
    assert t>m
    a=[0]*(t+1)
    for j in range(m+1):
        for k in range(j+1):
            a[t-m+k]+=(-1)**k*comb(t-m+j-1,j)*comb(j,k)
    return a

def interp(t,j,m):
    return (-1)**(m-j)*comb(t,j)*comb(t-j-1,m-j)
def mul(p,q):
    a=[F(0)]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            a[i+j]+=x*y
    return a
def test():
    cnt=0
    for m in range(0,15):
        for t in range(m+1,m+17):
            w=flat(t,m)
            for s in range(m+1):
                assert sum(comb(i,s)*x for i,x in enumerate(w))==(s==0)
            assert w[-1]==(-1)**m*comb(t-1,m)
            cnt+=1
    print('identity, jets, right endpoint:',cnt)
    cnt=0
    for n in range(5,13):
        d=[factorial(i)-1 for i in range(3,n+1)]
        r=sum(F(1,x) for x in d)
        # 不以无穷尾的近似代替 r，完全有限
        z0=sum(F(1,(x+1)**a) for x in d for a in range(1,4))
        for m in range(6):
            h=[z0]+[F(0)]*(m+6)
            for l in range(1,7):
                b=sum(F(1,x*(x+1)**3) for x in d)*l/21
                for i,c in enumerate(flat(m+l,m)): h[i]+=b*c
            assert sum(h)==r
            for j in range(m+1):
                q=[0]*j+[23,-7,0,11]
                y=mul(q,h)
                R=sum(interp(t,j,m)*y[t] for t in range(m+1,len(y)))
                high=sum(interp(t,j,m)*q[t] for t in range(m+1,len(q)))
                assert R==(r-z0)*q[j]+r*high
                den=z0.denominator*r.denominator
                assert (r.denominator*q[j])%z0.denominator != 0
                assert sum(abs(interp(t,j,m))*abs(y[t]-round(y[t]))
                     for t in range(m+1,len(y)))>=F(1,den)
                cnt+=1
    print('exact rational projections and forced distance:',cnt)
    for m in [1,2,5,10]:
        t=m+1
        print('m=',m,'atom=',t,'right coeff=',flat(t,m)[-1], 'width=',m+1)
if __name__=='__main__': test()
