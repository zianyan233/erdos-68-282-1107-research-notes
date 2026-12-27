"""反例攻击 I。所有贪心与极小间隔都是整数或有理精确计算。"""
from fractions import Fraction as F
from math import factorial as fac

def orbit(m,steps,forced=False):
    A=fac(m)
    rest=F(1,(m+1)*A-1) if forced else F(2,(2*m+1)*A)
    B0=A
    y=A*rest
    out=[];pre=[]
    for i in range(steps):
        b=(1/y+F(1,A)).__floor__()+1
        pre.append(A)
        assert b>=4 and F(1,A*b-1)<rest<=F(1,A*(b-1)-1)
        if i==0 and not forced:assert b==m+1
        if i>=1:assert b>=out[-1]-1
        if i>=2 and out[-1]<out[-2]:
            assert 4*b>pre[-3]*(out[-2]-1) and b>out[-2]+1
        out.append(b);A*=b
        y=b*y-1-F(1,A-1)
        rest-=F(1,A-1)
        assert y==A*rest and 0<y<=1 and rest<F(1,B0*2**(i+1))
    print('m',m,'forcing tie' if forced else 'generic','head',out[:8],
          'dips at',[i for i in range(1,steps) if out[i]<out[i-1]],
          'product bits',A.bit_length(),'steps',steps)
if __name__=='__main__':
    for m in (4,7,13,21):
        orbit(m,42)
        orbit(m,25,True)
