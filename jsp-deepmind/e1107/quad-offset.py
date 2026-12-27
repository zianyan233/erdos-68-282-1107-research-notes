from fractions import Fraction as F
from itertools import combinations
import runpy,sys,math
P=runpy.run_path('quad-local.py'); val=P['valuation']; wt=P['wt']
def test(p,z,r,need):
    xs,ds=z
    vs=[val(d,p) for d in ds]
    vx=[val(x,p) for x in xs]
    if any(v>0 and v<r and v+max(need)<r and w>=0 for v,w in zip(vs,vx)):return
    # 可能的负阶深度逐一检验（避碰也可用零）
    for i,w in enumerate(vx):
        if w>=0 and i:continue
        bs=[(0,vs)] if not i else []
        if w<0:
            x=-1/xs[i]
            bs.append((x,[v+r*val(1+x*a,p) for v,a in zip(vs,xs)]))
            w0=1
            for k in range(1,max(-w+1,-min(vs)//r-w+2)):
                b=x+p**k
                if any(y<0 and k<=-y and val(1+b*a,p)>y+k for y,a in zip(vx,xs)): continue
                bs.append((b,[v+r*val(1+b*a,p) for v,a in zip(vs,xs)]))
        for x,vvs in bs:
            for e in need.copy():
                if all(f+e==0 or f+e>=r for f in vvs):
                    print(r,p,e,x,*[','.join(map(str,g)) for g in (xs,ds,vs,vvs)],flush=True)
                    need.remove(e)
                    if not need:return
def search(p,r,s=9):
    need=set(range(1,r))
    z=[w[1] for w in sorted(dict((F(i,p**j),(j+abs(i),F(i,p**j))) for i in range(-s,s+1) for j in range(7) if i%p or j==0).values())]
    for i in range(r-2,len(z)):
        for ys in combinations(z[:i],r-2):
            ans=wt(r,ys+(z[i],))
            if ans:test(p,ans,r,need)
            if not need:return
    if need:print(p,'missing',sorted(need),flush=True)
if __name__=='__main__':
    r,s,*ps=map(int,sys.argv[1:])
    for p in ps:search(p,r,s)
