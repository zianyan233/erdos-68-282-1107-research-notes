"""小 p 时逐截面数射影点，核对中心化公式中的 p 次幂、符号、无穷远。"""
from itertools import product
from collections import Counter
import runpy
G=runpy.run_path('centered-traces.py')
def test(n,r,p):
    a,l=G['data'](n,r)
    assert len(l)==1 and p>r*n and p%r==1
    s=r+1
    def vertices(t):
        return [v for v in product(range(p),repeat=s) if sum(z**r for z in v)%p==t]
    aff,inf=vertices(n),vertices(0)
    wt=[0]*p
    hist=Counter()
    size=0
    for b in product(range(1,p),repeat=s):
        def val(v):return sum(x*y for x,y in zip(v,b))%p
        z=sum(val(v)==0 for v in inf)-1
        assert z%(p-1)==0
        f=Counter(map(val,aff))
        w=Counter(map(val,product(range(l[1]),repeat=s)))
        for v in range(p):
            e=f[v]+z//(p-1)-sum(p**j for j in range(s-1))
            assert e%p==0
            th=e//p
            hist[th]+=1
            size+=1
            for i,c in w.items():wt[(i-v)%p]+=c*th
    assert min(wt[1:])==max(wt[1:])
    nn,dd=G['sample'](n,r,p)
    assert (wt[0]-wt[1])*dd==p**(s-2)*nn
    print('n r p',n,r,p,'surfaces',size,'Theta',dict(sorted(hist.items())),
          'weight polynomial',wt,'Z',nn,dd,flush=True)
for n,r,p in [(1,3,7),(2,3,7),(1,4,5)]:test(n,r,p)

