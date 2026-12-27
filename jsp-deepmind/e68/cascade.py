"""仅在有限 m,D 上交叉检查原和的升阶乘多项式除法。"""
from math import comb, factorial
from fractions import Fraction

def mul(f, g):
    b = [0]*(len(f)+len(g)-1)
    for i,s in enumerate(f):
        for j,t in enumerate(g):
            b[i+j]+=s*t
    return b

def division(f, g):
    assert g[-1] == 1
    r = f.copy()
    q = []
    while len(r)>=len(g):
        a=r[-1]
        q.append(a)
        i=len(r)-len(g)
        for j,b in enumerate(g):
            r[i+j]-=a*b
        assert r.pop()==0
    return q[::-1] or [0],r

def cascade(n=72):
    pol=[[1]]
    fac = [factorial(d) for d in range(n+1)]
    for d in range(1,n+1):
        pol.append(mul(pol[-1],[d,1]))
    agg = [0]*(n+1)
    checks=0
    for m in range(2,n+1):
        base=pol[m].copy()
        base[0]-=1
        a=fac[m]
        rec=[]
        for d in range(n+1):
            q,r=division(pol[d],base)
            x=0
            if d>=m:
                x=fac[d]//a+sum(comb(d-m,j)*fac[d-j-1]//fac[m-1]*rec[j] for j in range(d-m+1))
            assert x==q[0] and (r or [0])[0]==fac[d]-(a-1)*x
            rec.append(x)
            agg[d]+=x
            err=Fraction(fac[d]-(a-1)*x,fac[d])
            if d<m:
                assert err==1
            else:
                jump=Fraction(comb(d-m,m),comb(d,m))
                assert 1-jump <= a*err <= 1-jump+jump/a
                assert (a*err == 1-jump)==(d<2*m)
                assert 0 < a*err <= 1
            checks+=1
    c=[0]+[agg[d]-d*agg[d-1] for d in range(1,n+1)]
    assert all(t>=0 for t in c)
    print('division/recurrence/positive-window checks', checks)
    print('coefficients c[2:16]',c[2:16])
    print('Q[2:16]',agg[2:16])
    print('D  m  P(J<m)  1-exp(-1) is the limit when D=m^2')
    for m in (5,10,20,50,100,250,500,1000):
        d=m*m
        print(d,m,float(1-Fraction(comb(d-m,m),comb(d,m))))
    print('PASS')
if __name__=='__main__':
    cascade()
