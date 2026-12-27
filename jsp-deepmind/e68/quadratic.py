"""Rigorous signs by outward integer intervals; the floats only choose the test indices."""
from math import exp, log, sqrt, factorial, pi

t=.8
for _ in range(8):
    t -= (2*t+log(1-t))/(2-1/(1-t))
a=t*(1-t)
C=exp(-1+1/(2*a)-a/(2*t*t))/(2*pi*sqrt(2*t-1))
b=-log(C)/(1/a-1/t)

def dtable(n,H):
    i=n-1
    P=H+2*factorial(n).bit_length()+90
    U=1<<P
    # Start far enough past the last required index so the width is O(1/U).
    end=i+H+1
    last=end+(P//(end.bit_length()-1)+4)
    # beta(j) differs from 1/j by (j-1)/(j*(j!-1)).
    facts=[1]
    while facts[-1] <= 4*U:
        facts.append(facts[-1]*len(facts))
    lo,hi=0,U
    out=[]
    for j in range(last,i,-1):
        if j<len(facts):
            u,v=facts[j-1]-1,facts[j]-1
            lo=((U+lo)*u)//v
            hi=((U+hi)*u+v-1)//v
        else:
            lo=(U+lo)//j-1
            hi=(U+hi+j-1)//j
        assert 0 <= lo <= hi <= U
        if j-1<=i+H:
            assert hi-lo<=5
            out.append((lo,hi))
    assert len(out)==H+1
    return out[::-1],U

def sign(a,b):
    if a>0: return 1
    if b<0: return -1
    raise AssertionError('unresolved interval')

def delta(T,h):
    l=u=0
    p=1
    for j in range(h+1):
        x,y=T[j]
        if p<0: x,y=y,x
        l+=p*x
        u+=p*y
        p=-p*(h-j)//(j+1)
    assert 0<=u-l<=5*(1<<h)
    return l,u

def small(n):
    # Independent finite rational bounds via the original series, not using the recurrence.
    H=n*n//4
    T,U=dtable(n,H)
    end=n+H+50
    facts=[factorial(j) for j in range(end+2)]
    for j in range(n,n+H+1):
        units=(facts[j-1]-1)*U*4096
        z=sum(units//(facts[k]-1) for k in range(j,end+1))
        lo,hi=T[j-n]
        assert lo*4096<=z+(end+1-j)+4*units//facts[end+1]+1
        assert z<=hi*4096
    sig=[]
    for j in range(H+1):
        l,u=T[0]
        sig.append(sign(l,u))
        T=[(x-v,y-w) for (x,y),(w,v) in zip(T,T[1:])]
    assert sig==sorted(sig,reverse=True)
    return sig.count(1)

def probe(n):
    pred=a*n*n+b*n
    j=round(pred)
    H=j+12
    T,U=dtable(n,H)
    if sign(*delta(T,j))<0:
        while sign(*delta(T,j-1))<0: j-=1
    else:
        while sign(*delta(T,j))>0: j+=1
    pl,pu=delta(T,j-1)
    ml,mu=delta(T,j)
    assert pl>0>mu
    if n<=44: assert j==small(n)
    # Logs display margins using bit lengths; comparisons above use exact integers.
    print(n,j,round(pred,6),round(j-pred,6),'signs + -','min_margin_bits',
          min(pl.bit_length(),(-mu).bit_length())-max((pu-pl).bit_length(),(mu-ml).bit_length()))

if __name__=='__main__':
    print('n=i+1; t,a,C,b =',t,a,C,b)
    print('n h_pair pred h_pair-pred')
    for n in [6,8,9,10,12,16,20,24,28,32,36,40,44,48,64,80,96,128,160,192,240]:
        probe(n)
