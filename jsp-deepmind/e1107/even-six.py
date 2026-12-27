"""固定 m 的 mH⁶：偶对称曲线局部证书搜索。仅返回各素数一个同余类，另由 Lean 验。"""
from math import gcd, isqrt
import sys,itertools
from functools import lru_cache
from fractions import Fraction
gaps=list(map(int,open('cubic-1e9.log').readlines()[1].split()[1:]))
@lru_cache(200000)
def facts(n):
    n=abs(n)
    assert n
    i=2; ans={}
    while i*i<=n:
        if not n%i:
            e=0
            while not n%i:n//=i;e+=1
            ans[i]=e
        i+=1 if i==2 else 2
    if n>1:ans[n]=1
    return ans
def quad(poly,x):
    a,b,c=poly
    return (a*x+b)*x+c
def vp(n,p):
    if n==0:return 999
    d=0
    while not n%p:n//=p;d+=1
    return d
def atprime(p,ex,polys):
    # v_p(c_i/L^3) + 3 v_p(q_i) = 0 或 ≥3
    n=max(0,max((5-e)//3 for e in ex))
    def dive(x,r,P):
        active=False
        for poly,e in zip(polys,ex):
            v=vp(quad(poly,x),p)
            if v>=r:
                if e+3*r<3:active=True
            elif e+3*v not in (0,) and e+3*v<3:return None
        if not active:return x,P
        assert r<n
        for y in range(x,x+P*p,P):
            ans=dive(y,r+1,P*p)
            if ans is not None:return ans
        return None
    return dive(0,0,1)
def curve(m,a,b,d):
    # d 可以有分母。系数 d,k=(m-d*a^3),P=(d*b^3-k)/2
    u,v=d.numerator,d.denominator
    K=m*v-u*a**3
    E=u*b**3-K
    N=K+u*a*b*b
    J=u*a*a*b-K
    if not u*K*E*N:return
    # 减小搜索量：奇 p|E 且阶≤2，p 不除 N v，须 p|J
    for p,h in facts(E).items():
        if p>2 and h<=2 and N%p and v%p and J%p:return
    polys=[(b*E,0,a*N-b*J),(-E,0,J+N),(-E,N,J),(-E,-N,J)]
    wt=[2*u,2*K,E,E]
    D=2*v*N**3
    U=0;M=1
    bad=set(facts(D))
    for w in wt:bad.update(facts(w))
    for p in sorted(bad):
        ex=[vp(w,p)-vp(D,p) for w in wt]
        ans=atprime(p,ex,polys)
        if ans is None:return
        x,P=ans
        U+=M*((x-U)*pow(M,-1,P)%P)
        M*=P
    # 实开区间内取简单有理点
    for i in range(1200):
        t=Fraction(i,200)
        if all(w*quad(poly,t)*D>0 for w,poly in zip(wt,polys)):
            return (m,a,b,u,v,U,M,t.numerator,t.denominator)
    return None
def run():
    B=int(sys.argv[1])
    A=int(sys.argv[2])
    rat=int(sys.argv[3])
    todo=set(map(int,sys.argv[4:])) or set(gaps)
    for b in range(1,B+1):
        for a in range(1,A+1):
            if gcd(a,b)!=1:continue
            v=a+b if rat else 1
            for m in sorted(todo):
                for j in range(1,min((m*v-1)//a**3,200000)+1):
                    if rat and not j%v:continue
                    # T=0 实点可行，约束 k 与 da²b、db³ 大小
                    k=m*v-j*a**3
                    if (j*b**3-k)*(j*a*a*b-k)<=0:continue
                    ans=curve(m,a,b,Fraction(j,v))
                    if ans:
                        print(' '.join(map(str,ans)),flush=True)
                        todo.remove(m);break
        if not todo:break
    print('# 未命中',*sorted(todo),flush=True)
if __name__=='__main__':run()
