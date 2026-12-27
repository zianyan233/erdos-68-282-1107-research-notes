"""二四次+二带公共一次因子的立方。★只检查必要的有限处，成功另给全局证明。"""
from fractions import Fraction as F
from math import isqrt
from collections import Counter
from functools import lru_cache
import runpy,sys
Z=runpy.run_path('quartic-test.py')
val,validity=Z['val'],Z['validity']
gaps=list(map(int,open('cubic-1e9.log').readlines()[1].split()[1:]))
def generate(t,x):
    if not t or t in (-2,2):return
    u=x*x-t*x+t*t-3
    if not u:return
    a=-(x**3-3*x+t)/u
    B=x+a;C=x*B-a*t-3
    d=B*B-4*C
    if d<=0:return
    y=F(isqrt(d.numerator*d.denominator),d.denominator)
    if y*y!=d:return
    S=sorted([x,(-B+y)/2,(-B-y)/2])
    if len(set(S))!=3:return
    cs=[(v+t+a)/((v-r)*(v-s)) for i,v in enumerate(S) for r,s in [S[i+1:]+S[:i]]]
    assert sum(cs)==0 and sum(v*c for v,c in zip(S,cs))==1
    if not all(cs):return
    for i,c in enumerate(cs):
        z=S[i];r,s=S[i+1:]+S[:i];b,h=cs[i+1:]+cs[:i]
        if b*h<=0:continue
        A,B,C,D=-b/c,-h/c,(2+t)/c,(2-t)/c
        if C<0 and D>0:return
        us=z-r,z-s,z-1,z+1
        for j in range(5):
            assert A*(j-us[0])**4+B*(j-us[1])**4+C*(j-us[2])**3+D*(j-us[3])**3==j**4
        return ((A,B,C,D),us)
@lru_cache(None)
def fac(n):
    d=2;out=[]
    while d*d<=n:
        if d>150000:return None
        if n%d==0:
            out.append(d)
            while n%d==0:n//=d
        d+=1 if d==2 else 2
    if n>1:out.append(n)
    return tuple(out)
def search(table):
    total=set();counts=Counter();goodtypes=Counter()
    for par,params in table.items():
        (A,B,C,D),vs=par
        vals=[A.numerator,B.numerator,A.denominator]
        if any(fac(i)==None for i in vals):
            counts['skip']+=1;continue
        primes=set().union(*(fac(i) for i in vals))
        bad=set()
        for p in primes:
            if not validity(p,par,1,0):bad.add(p)
        counts[len(bad)]+=1
        for m in gaps:
            if any(m%p for p in bad):continue
            if all(validity(p,par,1,val(m,p)) for p in fac(m)):
                if m not in total:print('cover',m,params,*par[0],*vs,flush=True)
                total.add(m)
        if not bad:
            goodtypes['good']+=1
            for p in (2,3,5,7,11,13,17,19,23,29,31,37,41,53):
                for e in (1,2):
                    if validity(p,par,1,e):goodtypes[(p,e)]+=1
    print('tested',len(table),counts,'ok-types',goodtypes)
    print('gap count',len(total),sorted(total))
if __name__=='__main__':
    table={}
    for l in open(sys.argv[1]):
        p,n,i,j=map(int,l.split());q=generate(F(p,n),F(i,j))
        if q and q not in table:table[q]=(p,n,i,j)
    search(table)
