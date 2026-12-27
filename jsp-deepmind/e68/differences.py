"""机制 G。判定用整数和 Fraction；小数仅指示尺度。"""
from math import factorial as fac, comb, log, exp, prod
from fractions import Fraction as F

def critical(s,h,a,b):
    k=s*a//b
    # 首移项 D^h((i+1)^-k)，另有非负余量，且受原余尾控制。
    p=sum((-1)**j*comb(h,j)*F(s+1,s-h+j+1)**k for j in range(h+1))
    q=p+2*F(s+1,(s-h+1)*(s-h+2))**k
    assert p>0
    lo,hi=(exp((log(x.numerator)-log(x.denominator))/h) for x in (p,q))
    # 只对有理 p,q 作严格的越界判断，不从浮点推断。
    return k,round(lo,5),round(hi,5),('>' if p>1 else '<' if q<1 else '?')

def enclose(M):
    u=1<<136
    a=1; n=1; v=0
    while a<8*M*u:
        n+=1;a*=n
        v+=u*M//(a-1)
    return F(v,u),F(v+n+2,u)

def columns(m,h,M,k):
    assert m>=2*h>0 and h%2==0 and k>=1
    powers=[fac(m)**k]; ints=[0]
    s=m
    while powers[-1]<=2*M:
        s+=1
        t=s**k
        powers.append(powers[-1]*t)
        ints.append(ints[-1]*t+1)
    L=M; U=0; Bm=None
    z=[(-1)**j*comb(h,j) for j in range(h+1)]
    bound=F()
    for i in range(len(powers)-1,h-1,-1):
        B=sum(z[j]*powers[i-j] for j in range(h+1))
        V=sum(z[j]*ints[i-j] for j in range(h+1))
        assert powers[i]<=2*B<=2*powers[i]
        c,L=divmod(L,B)
        assert c<2*(m+i+1)**k
        U+=c*V
        if i==h:Bm=B
        if c:bound+=F(2*c,4**h*(m+i-2*h+1)**k)
    assert L<(Bm or fac(m+h)**k)
    digit=L//powers[0]
    P=digit*sum(F(fac(m),fac(m+i))**k for i in range(1,h+1))
    return U,P,bound+F(2,(m+1)**k)+F(2,(m+h+1)**k)

def endpoint(m,h,b):
    W=fac(m)*prod(fac(j)-1 for j in range(2,m+1))
    M=b*W; K=3*m//5
    G=(fac(m+h)//fac(m))**K
    A=sum(M//(fac(j)-1) for j in range(2,m+1))
    P=F();err=F(4*M,fac(m+1)**(K+1))
    for k in range(1,K+1):
        u,p,e=columns(m,h,M,k)
        A+=u;P+=p;err+=e
    assert G%P.denominator==0
    lo,hi=enclose(M)
    assert 0<lo-A-P<=hi-A-P<err
    d=min(P%1,(-P)%1)
    return M.bit_length(),P.denominator.bit_length(),float(lo-A-P),float(d),d>F(1,8)

if __name__=='__main__':
    for s,h in ((100,6),(240,10),(500,14)):
        for a,b in ((1,2),(13,20),(7,10),(1,1)):
            print('s,h',s,h,'k,rootLo,rootHi,vs1',critical(s,h,a,b),'limit',round(exp(a/b)-1,5))
    for m,h in ((8,2),(12,4),(16,6),(24,8),(32,10),(48,14)):
        for b in (1,2,4):
            print('m,h,b',m,h,b,'Mbits,Pdenbits,err,dist,out',endpoint(m,h,b),flush=True)
