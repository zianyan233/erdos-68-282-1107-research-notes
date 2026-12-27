from fractions import Fraction
from math import gcd, factorial, isqrt
def check(n=100):
    h=[Fraction(0),Fraction(0)]
    d=[factorial(i)-1 for i in range(n+1)]
    for i in range(2,n+1):
        h.append(h[-1]+Fraction(1,d[i]))
    cases=0
    for a in range(2,n):
        D=G=1
        for b in range(a+1,min(n,a+2*isqrt(a)+4)+1):
            k=b-a
            D*=d[b]
            for i in range(a+1,b):
                G*=gcd(d[i],d[b])
            B=(h[b]-h[a]).denominator
            QQ=h[a].denominator*h[b].denominator
            assert B*G**2%D==0 and QQ%B==0
            assert D*b**((k**3-k)//3)>=G**2*d[a+1]**k
            cases+=1
    print("exact block checks",cases,"N",n)
if __name__=="__main__":check()
