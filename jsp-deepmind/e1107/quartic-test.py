import sys,runpy,math
from fractions import Fraction as F
P=runpy.run_path('quad-find.py');val=P['val'];fac=P['factors']
def weights(l):
    M,a,s,t,r=l
    b=M-a
    x,y,z,w=[a*s**i+b*t**i for i in range(1,5)]
    L=3*x*w-2*y*z
    d=4*x*z-3*y*y
    u,v=F(L+r,2*d),F(L-r,2*d)
    C=(2*y-4*x*v)/(u-v)
    D=4*x-C
    assert C>0 and D>0
    for i in range(5):
        q=a*(i-s)**4+b*(i-t)**4+C*(i-u)**3+D*(i-v)**3
        assert q==M*i**4
    return (a,b,C,D),(s,t,u,v)
def validity(p,par,M,e=0):
    # X is shift/H; centers 1/s,...,0
    cs,vs=par;cs=[val(c,p)-val(M,p)+e for c in cs]
    if all(x==0 or x>=3 for x in cs[:2]): return (F(0),0)
    roots=[F(1,v) if v else None for v in vs]+[F(0)]
    av=[val(v,p) if v else 0 for v in vs]
    for x in roots:
        if x is None:continue
        distances=[val(y-x,p) if y is not None else None for y in roots]
        ks=av+[k for k in distances if k!=None and k<10000]+cs
        for k in range(-max(map(abs,ks))-4,2*max(map(abs,ks))+8):
            r=[0 if d==None else min(k,d)+a for d,a in zip(distances,av)]
            vals=[cs[0]+4*r[0],cs[1]+4*r[1]]+[cs[j]+3*r[j]+min(k,distances[4]) for j in (2,3)]
            if any(t!=0 and t<3 for t in vals):continue
            omit={P['v0']((y-x)*F(p)**(-k),p) for y,d in zip(roots,distances) if d==k}
            if len(omit)==p-1:continue
            a=next(i for i in range(1,p) if i not in omit)
            return (x+a*F(p)**k, vals)
    return None
def test(inp,verbose=0):
    par=weights(inp); M=inp[0];sources=set(fac(M))|set(fac(inp[1]))|set(fac(M-inp[1]))
    failures={}
    for p in sources:
        good=tuple(bool(validity(p,par,M,e)) for e in range(4))
        if not good[0]: failures[p]=[i for i,v in enumerate(good) if v]
    ok=[]
    for m in misses:
        if any(not validity(p,par,M,val(m,p)) for p in failures):continue
        if all(validity(p,par,M,val(m,p)) for p in sources|set(fac(m))):
            ok.append(m)
    if ok or verbose:print(' '.join(map(str,inp[:4])),failures,'covered',*ok,flush=True)
    return ok
if __name__=='__main__':
    misses=list(map(int,open('cubic-1e9.log').readlines()[1].split()[1:]))
    hit=set()
    for line in open(sys.argv[1]):
        hit.update(test(list(map(int,line.split())),len(sys.argv)>2))
    print('count',len(hit),'covered',sorted(hit))
