"""投影点 0..p^d-1、(pa:1)；约去末根，经 Smith 分解作必要的完全检验。"""
from itertools import combinations_with_replacement
from math import gcd,lcm
import runpy,sys
prod=runpy.run_path('node-place.py')['prod']
def possible(r,p,k,alltypes=False):
    W=lcm(*range(1,r+2))
    mu=[W//(i+1) for i in range(r+1)]
    q=p**k
    pts=[(i,1) for i in range(q)]+[(1,j) for j in range(0,q,p)]
    count=0;good=0
    for roots in combinations_with_replacement(pts,r-2):
        a=prod(roots)
        A,B,C=(sum(v*m for v,m in zip(a,mu[i:])) for i in range(3))
        count+=1
        if (A*C-B*B)%(q*gcd(A,B,C,q)):continue
        good+=1
        if not alltypes:
            print(r,p,k,'possible',roots,(A%q,B%q,C%q),flush=True)
            return True
    print(r,p,k,'total',count,'good',good,flush=True)
    return good>0
if __name__=='__main__':
    for a in sys.argv[1:]:
        r,p,kmax=map(int,a.split(','))
        for k in range(1,kmax+1):
            if not possible(r,p,k):break
