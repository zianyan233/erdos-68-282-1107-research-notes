"""位窗漏差的有理有限检验；不对 S 作任何浮点判定。"""
from math import factorial,lcm
from fractions import Fraction as F
from collections import defaultdict

def layout(m,h,B,cap=40):
    # 全部 n>m, k>=1，近似窗口长度 h；当 (n-h)!^k>B 时主项恒为零。
    rows=[]; w=1
    for n in range(m+1,cap+1):
        a=factorial(max(0,n-h))
        if a>B:break
        if a==1:raise ValueError('这里要求 h≤m−1')
        e=factorial(n)//a
        x=y=1
        while x*a<=B:
            x*=a;y*=e
            rows.append((x,y))
            w=lcm(w,y)
    assert factorial(cap-h)>B
    return rows,w

def check(m,h,B):
    rows,w=layout(m,h,B)
    groups=defaultdict(list)
    r={}; cases={}
    for u in range(B+1):
        a=sum(u//x*(w//y) for x,y in rows)
        r[u]=a
        key=a%w;groups[key].append(u)
        if len(groups[key])>1:
            v=groups[key][-2]
            delta=u-v
            leak=a-r[v]-r[delta]
            assert leak==sum(w//y for x,y in rows if u%x<v%x)
            cases.setdefault('borrow' if leak else 'clean',(u,v,delta,F(leak,w),F(r[delta]%w,w)))
    return len(rows),w,len(groups),cases
if __name__=='__main__':
    for m,h,b in [(4,2,500),(5,2,10000),(6,2,50000),(7,3,30000),(9,3,50000)]:
        print(m,h,b,check(m,h,b))
