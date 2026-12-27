"""逐列混合清除所需最小 M 的有限精确搜索，不以对数或浮点数剪枝。"""
from math import factorial,lcm,log
from itertools import product

def columns(n):
    X=factorial(n)
    out=[]
    for i in range(n,1,-1):
        a=factorial(i)
        r=a
        while r*a<=X:r*=a
        out.append((i,a-1,r))
    return out

def search(n):
    cols=columns(n)
    best=lcm(*(r for _,_,r in cols))
    calls=0
    def dfs(j,m):
        nonlocal calls,best
        calls+=1
        if m>=best:return
        while j<len(cols):
            _,d,r=cols[j]
            if m%d and m%r:break
            j+=1
        if j==len(cols):
            best=m
            return
        for y in sorted({lcm(m,d),lcm(m,r)}):
            dfs(j+1,y)
    dfs(0,1)
    assert all(not(best%d and best%r) for _,d,r in cols)
    if n<=15:
        assert best==min(lcm(*c) for c in product(*(x[1:] for x in cols)))
    return best,[i for i,d,r in cols if best%r],calls

if __name__=='__main__':
    for n in [3,4,5,6,7,8,9,10,12,15,20,30,50,80,100,150,200,300]:
        m,ds,c=search(n)
        print(n, 'bits',m.bit_length(),'logM/logX',round(log(m)/log(factorial(n)),6),
              'whole-only',ds,'nodes',c,flush=True)
