"""从有理常和族及 CRT 类生成纯整数二次根的 Lean 数据。"""
from math import gcd
from fractions import Fraction as Q
import sys,runpy,itertools
lib=runpy.run_path('even-six.py')
facts,quad=lib['facts'],lib['quad']
def split(n):
    x,y,z=1,1,1
    for p,e in facts(n).items():
        assert e>=3,(n,p,e)
        if e%3==1:e-=4;y*=p
        if e%3==2:e-=5;z*=p
        x*=p**(e//3)
    assert n==x**3*y**4*z**5
    return x,y,z
def even(m,a,b,u,v,U,M,s,t):
    K=m*v-u*a**3
    E=u*b**3-K
    N=K+u*a*b*b
    J=u*a*a*b-K
    polys=[(b*E,0,a*N-b*J),(-E,0,J+N),(-E,N,J),(-E,-N,J)]
    wt=[Q(w,2*v*N**3) for w in (2*u,2*K,E,E)]
    return m,polys,wt,U,M,Q(s,t)
def make(m,polys,wt,U,M,t):
    assert M>0
    U+=(int((t-U)//M)-1)*M
    data=[]
    for (a,b,c),w in zip(polys,wt):
        A=a*U*U+b*U+c;B=(2*a*U+b)*M;C=a*M*M
        g=gcd(A,B,C)*(1 if w>0 else -1)
        W=w*g**3
        assert W.denominator==1
        data.append([A//g,B//g,C//g,*split(int(W))])
    for i in range(7):
        assert sum((a+b*i+c*i*i)**3*x**3*y**4*z**5 for a,b,c,x,y,z in data)==m
    D=1
    while True:
        l=int(((t-U)*D)//M);r=l+1
        def pos(a,b,c,*_):
            return min(a*D*D+b*D*l+c*l*l,a*D*D+b*D*r+c*r*r,
                       2*a*D*D+b*D*(l+r)+2*c*l*r)>0
        if all(pos(*row) for row in data):break
        D*=2
    return m,D,l,data
def reduce_step(m,polys,wt,U,M,t):
    n=M
    for p,e in facts(M).items():
        for j in range(e):
            try:make(m,polys,wt,U,n//p,t)
            except AssertionError:break
            n//=p
    return make(m,polys,wt,U,n,t)
def load():
    out={}
    for fn in ['even-six.log','even-six-rat.log','signed-six.log']:
        for ln in open(fn):
            if ln.startswith('#'):continue
            t=reduce_step(*even(*map(int,ln.split())))
            out[t[0]]=t
    return out
if __name__=='__main__':
    out=load()
    for m in sorted(out):print(m,*out[m][1:])
    print('# rows',len(out),'D max',max(t[1] for t in out.values()))
