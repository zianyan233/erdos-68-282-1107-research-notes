import runpy,math,sys,json
from collections import defaultdict
from itertools import combinations
from fractions import Fraction as F
P=runpy.run_path("quad-local.py")
val=P['valuation']
def prime(p):return p>1 and all(p%d for d in range(2,math.isqrt(p)+1))
def factors(n):
    n=abs(n);d=2
    assert n
    while d*d<=n:
        if not n%d:
            yield d
            while not n%d:n//=d
        d+=1
    if n>1:yield n
def v0(x,p):return int(x.numerator*pow(x.denominator,-1,p))%p

def table(r,m,Q,xs,ds):
    ws=[v*Q for v in xs]
    cs=[d*m for d in ds]
    B=1
    for p in set().union(*(set(factors(t)) for u in ws+cs for t in [u.numerator,u.denominator])):
        b=0
        while any((f:=val(c,p)+b+r*min(b,val(w,p)))!=0 and f<r for w,c in zip(ws,cs)):
            b+=1
        if b and Q%p==0:return None
        B*=p**b
    rows=[]
    for w,c in zip(ws,cs):
        g=F(math.gcd(B*w.denominator,w.numerator),w.denominator)
        d,b,k=c*B*g**r,B/g,w/g
        assert all(u.denominator==1 and u>0 for u in [d,b,k])
        if not all(int(k)%p==0 for p in factors(Q)):return None
        rows.append([int(d),int(b),int(k)])
    for j in range(r+1):
        assert sum(d*b**(r-j)*w**j for d,b,w in rows)==m*F(r+1,r+1-j)*B**(r+1-j)*Q**j
    return B,rows
def search4(p,T):
    r=4;M=P['moments'](r)
    L=defaultdict(list)
    for i in range(1,T+1):
        for j in range(1,T+1):
            if i%p and j%p and math.gcd(i,j)==1:
                L[v0(F(i,j),p)].append(F(i,j))
    N=0;best=0
    for x in L:
        for y in L:
            if x==y:continue
            z=[x,x,y,y]
            vs=[sum(a*b for a,b in zip(M,P['poly'](s))) for s in [z,z[1:],z[:-1]]]
            if v0(vs[0],p) or not all(v0(v,p) for v in vs[1:]):continue
            for u,v in combinations(L[x],2):
                for w in L[y]:
                    if min(u,v,w)>F(5,4) and max(u,v,w)<3:continue
                    q=P['wt'](r,[u,v,w])
                    if not q:continue
                    xs,ds=q
                    if min(xs+ds)<=0 or any(val(d,p)!=-1 for d in ds):continue
                    N+=1
                    B,rows=table(r,p,p,xs,ds)
                    if not best or B<best:
                        print('score',B,'at',*[str(x) for x in xs],flush=True)
                        best=B
                        result=dict(r=r,m=p,B=B,rows=rows,xs=list(map(str,xs)),ds=list(map(str,ds)))
    print('candidates',N,'limit',T)
    if best: print(json.dumps(result))
if __name__=='__main__':
    p,t=map(int,sys.argv[1:])
    assert prime(p)
    search4(p,t)
