
"""种子及连续三元组的两个好约化素数证书。"""
import runpy
from fractions import Fraction as Q
from math import gcd
rule=runpy.run_path("shared-data.py")["weights"]
xs=[Q(s) for s in "-237/245 -273/395 -1/5 1/7 11/21 9/10".split()]
def project(ys,w,j):
    a,b,c=ys[j:j+3]
    outside=ys[:j]+ys[j+3:]
    def t(u):
        m=Q(1)
        for v in outside:m*=u-v
        return m
    # A: weight at 0; B: at 1; C: infinity, under s=(b-c)(x-a)/(b-a)(x-c)
    return (w[j]*t(a)*((b-a)*(a-c))**4, w[j+1]*t(b)*((b-a)*(b-c))**4, w[j+2]*t(c)*((b-c)*(c-a))**4)
def normalize(qs):
    from math import lcm
    d=lcm(*(v.denominator for v in qs))
    v=[int(d*i) for i in qs];g=gcd(*v)
    return tuple(int(i//g)*(1 if v[0]>0 else -1) for i in v)
def good(p,A,B,C):
    return (A*B*C*((A*B+B*C+C*A)**3-27*(A*B*C)**2))%p!=0
def count(p,A,B,C):
    # complete-intersection of equations -A xyz+B(1-x)(1-y)(1-z)=0, B(1-x)(1-y)(1-z)+C=0
    # in projective coordinates third coordinate (x-a) evaluated with leading term, projections x,y affine or infinity
    coords=[(j,1) for j in range(p)]+[(1,0)]
    vals=[(-x%p,(y-x)%p,y) for x,y in coords]
    k=0
    for i in vals:
        for j in vals:
            r,s,t=[(i[m]*j[m]*w)%p for m,w in enumerate((A,B,C))]
            # evaluate in z=(P:Q); actual infinity-evaluation of each form is Q
            # -r P + s(Q-P)=0,  s(Q-P)+t Q=0
            if ((r+s)*(s+t)-s*s)%p==0:
                assert (r,s,t)!=(0,0,0)
                k+=1
    return k
def certify(xs):
    ws=rule(len(xs)+1,xs);print('roots',*xs);print('weights',*ws)
    certs=[]
    for j in range(len(xs)-2):
        T=normalize(project(xs,ws,j));print('ABC',j,T)
        R=[]
        for p in range(5,180):
            if any(p%i==0 for i in range(2,p)):continue
            if not good(p,*T):continue
            n=count(p,*T)
            assert n%3==0
            ok=False
            for q,m in R:
                if gcd(n,m)==3 and n%q and m%p:
                    print('  reductions',q,m,p,n);certs.append((T,(q,m),(p,n)))
                    ok=True;break
            if ok:break
            R.append((p,n))
        if not ok:print('  failed',R)
    return certs
if __name__=="__main__":
    certify(xs)

