"""W6–7 数值交叉核验，非证明；用 f(χ)=2f(x) 校正有限规模。"""
import math
from rounding import lgamma, log, psi, freq, sqrt
def f(t): return (t+.5)*log(t)-t+.5*log(2*math.pi)
def df(t): return log(t)+.5/t
def inv(u):
    i=max(2,u/max(log(max(u,1)),1))
    for _ in range(7):i-=(f(i)-u)/df(i)
    return i
def main(N):
    us=(.05,.1,.2,.3,.35);obs=[0]*len(us)
    j=10; mass=0; L=0
    # midpoint quadrature; blocks doubling ratio ~=1.01
    lo=20
    while lo<N:
        hi=min(N,lo+max(1,lo//100))
        x=(lo+hi)/2;L+=(hi-lo)/df(inv(f(x)/2))
        lo=hi
    for n in range(20,N+1):
        y=lgamma(n+1)
        while 2*lgamma(j+2)<y:j+=1
        val=sum(psi(y-2*lgamma(i+1)) for i in range(j-1,j+3))
        mass+=val
        for m,u in enumerate(us):obs[m]+=val>u
    c=sum((-1)**(k+1)/k**1.5 for k in range(1,200001))/math.pi
    print('N',N,'L',round(L,2),'L/(N/logN)',round(L*log(N)/N,5))
    print('obs/expected',[(u,round(o/(L*freq(u)),5)) for o,u in zip(obs,us)])
    print('moment corrected vs const',round(mass/L,7),round(c,7))
if __name__=='__main__':
    for N in (10**4,10**5,10**6):main(N)
