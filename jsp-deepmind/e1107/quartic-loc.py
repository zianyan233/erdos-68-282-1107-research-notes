from fractions import Fraction as F
import math
def coeff(s,t):
    E=(t+2*s*s)/3
    if (E-s)*(E-s*t)*(2*E-s-s*t)==0: return
    q=(E-s*t)/(E-s)
    D=(E-s)/(q*(q+1))
    C=s+q*D
    A=1-C-D; B=t*t-C-q**4*D
    if A*B*C*D==0:return
    return A,B,C,D,q
def v(x,p=2):
    if not x:return 999
    n=abs(x.numerator);d=x.denominator
    if p==2:return (n&-n).bit_length()-(d&-d).bit_length()
    i=0
    while n%p==0:n//=p;i+=1
    while d%p==0:d//=p;i-=1
    return i
def test(s,t,h=2,p=2):
    c=coeff(s,t)
    if c is None:return
    A,B,C,D,q=c
    vals=[v(i,p)+h for i in c[:4]]
    for X,Y in [(1,0),(0,1)]+[(1,k) for k in range(-10,10) if k]+[(k,1) for k in range(2,11,2)]:
        z=X**2+2*s*X*Y+t*Y**2
        if not z:continue
        v0=v(z,p)
        w=[a+4*v(b,p)-2*v0 for a,b in zip(vals,(X,Y,X+Y,X-q*Y))]
        if all(j==0 or j>=3 for j in w):return c,(X,Y),w
if __name__=='__main__':
    for h in [2]:
        res=[]
        for d in (1,2,4,8):
            for t0 in range(1,45):
                t=F(t0,d)
                for s0 in range(-27,28):
                    s=F(s0,d)
                    if s*s>=t:continue
                    r=test(s,t,h)
                    if r is None or min(r[0][:4])<=0:continue
                    c,xy,w=r
                    res.append((sum(abs(i.numerator)+i.denominator for i in c),s,t,c,xy,w))
        for r in sorted(res)[:12]:print(*r)
        print('hits',len(res))
