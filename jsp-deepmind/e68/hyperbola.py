from math import factorial, isqrt, log
from fractions import Fraction
def primes(n):
    for i in range(2,n+1):
        if all(i%j for j in range(2,isqrt(i)+1)):yield i
def vp(n,p):
    k=0
    while n%p==0:k+=1;n//=p
    return k
def exponent(x,b):
    y=1;k=0
    while y*b<=x:y*=b;k+=1
    return k
def data(x):
    f=1; n=1;s=Fraction(0);maxpow={}
    while f*(n+1)<=x:
        n+=1;f*=n
        k=exponent(x,f)
        s+=Fraction(f**k-1, f**k*(f-1))
        for p in primes(n):
            a=k*vp(f,p)
            best,winners=maxpow.get(p,(0,[]))
            if a>best:maxpow[p]=a,[n]
            elif a==best:winners.append(n)
    ok=ties=0
    for p in primes(n):
        K=exponent(x,factorial(p))
        if p>=17 and K>exponent(x,factorial(p+1)):
            assert maxpow[p]==(K,[p]) and vp(s.denominator,p)==K
            ok+=1
        if len(maxpow[p][1])>1: ties+=1
    return n,ok,ties,round(log(s.denominator)/log(x),5)
if __name__=='__main__':
    print('log2_X n isolated_ge17 ties log_B/log_X')
    for a in [10,25,50,100,300,750,1500,3000,5000,10000]:
        print(a,*data(2**a),flush=True)
    for p in primes(160):
        for n in range(p+1,600):
            v=vp(factorial(n),p)
            if factorial(n)<factorial(p+1)**v:
                print('strong gap fails',p,n,v);break
