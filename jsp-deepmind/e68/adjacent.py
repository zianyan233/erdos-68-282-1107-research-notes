"""相邻阶乘幂基：用两种解析公式、分数误差界及直接级数相互核查。"""
from math import factorial as fac, comb, prod
from fractions import Fraction as F
from differences import columns as lowcols, enclose

def pade(k,d,s):
    A=[comb(k+d,d-j)*comb(d+j,j) for j in range(d+1)]
    p=sum(c*s**j for j,c in enumerate(A))
    q=sum((-1)**(d-j)*c*(s+1)**j for j,c in enumerate(A))
    return p,q

def rem(k,d,s):
    return sum(comb(k+d,a)*comb(k-1-a,d)*s**a for a in range(k-d))

def identity(k,d,s):
    p,q=pade(k,d,s); r=rem(k,d,s)
    c=fac(k+d)//(fac(k-d-1)*fac(d)**2)
    ri=c*sum(comb(k-d-1,j)*s**(k-d-1-j)*F(fac(d+j)*fac(d),fac(2*d+j+1)) for j in range(k-d))
    assert p*s**k-q*(s+1)**k==(-1)**(d+1)*r
    assert ri==r
    assert comb(k+d,2*d+1)*s**(k-d-1)<=r<=comb(k+d,2*d+1)*(s+1)**(k-d-1)

def locate(k,d,s):
    p,q=pade(k,d,s)
    # r_s 用前 5 次移位加正尾双向估计；r_(s-1)=(1+r_s)/s^k。
    v=F(1); lo=F()
    for i in range(s+1,s+6):
        v/=i**k;lo+=v
    hi=lo+2*v/(s+6)**k
    l=(p*lo-q*(1+lo)/s**k)*(s+1)**k
    u=(p*hi-q*(1+hi)/s**k)*(s+1)**k
    assert p*s**k>q
    return l,u

def degree(k):return 2*((k-4)//8)+1

def highcols(m,k,M):
    d=degree(k)
    assert 4*d<=k<4*d+8 and d%2
    A=fac(m)**k; U=0; values=[]
    for s in range(m+1,2*m*m+1):
        a=s**k
        p,q=pade(k,d,s)
        B=(p*a-q)*A; V=p*(a*U+1)-q*U
        assert 0<q<p and p*A*a<=2*B
        assert p*a-q*(s+1)**k>2*q
        if values:assert values[-1][0]<B<=8*s**k*values[-1][0]
        if B>M:break
        values.append((B,V,s)); A*=a; U=a*U+1
    else:raise ValueError('grid too short')
    L=M;intpart=0;bound=F()
    for B,V,s in values[::-1]:
        coeff,L=divmod(L,B)
        assert coeff<8*(s+1)**k
        intpart+=coeff*V
        if coeff:
            bound+=F(4*2**(k+d)*coeff,s**(d+1)*(s+1)**k)
    a=L//fac(m)**k
    return intpart,F(a,(m+1)**k),bound+F(1,(m+1)**k)+F(4*comb(2*d,d)*(m+1)**d,(m+2)**k)

def verify(m,b):
    W=fac(m)*prod(fac(i)-1 for i in range(2,m+1));M=b*W;K=3*m//5
    Z=sum(M//(fac(i)-1) for i in range(2,m+1))
    U=F();upper=F(4*M,fac(m+1)**(K+1))
    for k in range(1,K+1):
        z,p,e=lowcols(m,2,M,k) if k<4 else highcols(m,k,M)
        Z+=z; U+=p; upper+=e
    D=(m+1)**K * (m+2)**3
    assert D%U.denominator==0
    lo,hi=enclose(M)
    assert 0<lo-Z-U<=hi-Z-U<upper
    return M.bit_length(),U.denominator.bit_length(),round(float(lo-Z-U),8),round(float(min(U%1,(-U)%1)),7),min(U%1,(-U)%1)>F(1,8)

if __name__=='__main__':
    count=0
    for k in range(2,39):
        for d in range(k):
            for s in (1,5,2*k):
                identity(k,d,s);count+=1
    print('Pade exact triples',count)
    neg=[];tested=0
    for k in range(2,80):
        d=degree(k) if k>=4 else 1
        for s in (2*k,3*k,5*k,20*k):
            l,u=locate(k,d,s)
            if k>=4:
                assert 0<l<=u<=F(4*2**(k+d),s**(d+1))
                tested+=1
            if u<0:neg.append((k,d,s))
    print('rigorously positive bounds',tested,'negative when forcing k<4',neg)
    for m in (8,16,24,32,48,60,72):
        for b in (1,2,4):
            print('m,b',m,b,'Mbits,Udenbits,err,dist,out',verify(m,b),flush=True)
