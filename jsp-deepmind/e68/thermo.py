"""只用 Python 标准库；检验 Thermo.md 的正核、两个尺度与离散能量。"""
from math import factorial as f, exp, pi, sqrt, cos, ceil, prod, floor, log, fsum
from fractions import Fraction as F
d = [f(i)-1 for i in range(80)]
def th(t,x=0.):
    y=x-round(x)
    if t<1:
        return fsum([1.]+[2*exp(-pi*k*k/t)*cos(2*pi*k*y)
                for k in range(1,1+ceil(sqrt(13*t)))])/sqrt(t)
    return fsum(exp(-pi*t*(k-y)**2) for k in range(-4,5))

def radial(n,tau):
    # 比较真 h 和（截去非常远的尾）与两尺度积分分离式
    t=tau/d[n]; m=n+1
    T=fsum(1/k for k in d[m+1:])
    B=1/d[m]+T
    L=d[m]*T/B
    R=th(t*L)/th(t*d[n])/(t*sqrt(d[n]*B))
    def K(h):
        q=h*h*t
        s=1.
        for k in d[3:]:
            if t*k>50 and h*4<k: s*=exp(-pi*q/k)
            elif t*k>=.06: s*=th(t*k,h/k)/th(t*k)
        return s
    M=ceil(5*d[n+2]/sqrt(t*d[n+2]))
    # 若第二组峰中心在此界外，单用随后的尾界不够
    M=max(M,ceil(sqrt(17/(t*L))*d[m]+5/sqrt(t*B)))
    M=max(M,ceil(sqrt(17/(t/d[n+3])))) if t*d[n+2] < 38 else M
    # 仅 n<=6 暴力逐点，高 n 用抽样
    step=max(1,floor(d[n]/500))
    tot=(1+2*fsum(K(h) for h in range(step,M+1,step)))*step
    print(f'n={n:2d} tau={tau:.2f}  step={step:6d}  Zt/sqrt(n)={tot*t/sqrt(n):.11f} '
          f'vs {R*t/sqrt(n):.11f} rel={tot/R-1:+.3g}')
    return tot/R-1

def checks():
    # 有限真实尾用下一个 1/d 补入；对偶最小能量是连续余部松弛
    def cost(x,coeff):
        B=sum(coeff,F(0))
        return x*x/B
    for r in range(4,13):
        a=[F(1,k) for k in d[3:r+5]]
        B=sum(a,F(0))
        for l in range(221):
            x=F(l-110,43)
            c=a[0]; T=B-c
            q=round(x/B)
            delta=cost(x-q*c,a[1:])+c*q*q-cost(x,a)
            assert delta==c*B/T*(q-x/B)**2
            assert 0<=delta<=c*B/(4*T)
        for h in range(0,271):
            E=sum(c*round(h*c)**2/c**2-2*h*round(h*c)+h*h*c for c in a)
            assert (E-B*h*h).denominator==1
            assert E==sum((h*c-round(h*c))**2/c for c in a)
    print('exact completion, rounding and energies:',9*(221+271),'tests')
if __name__=='__main__':
    checks()
    for n in (4,5,6,7,8,10,13,19):
        err=radial(n,1.)
        if n>=7: assert abs(err)<.001
    for n in (9,14): radial(n,.45); radial(n,2.5)
