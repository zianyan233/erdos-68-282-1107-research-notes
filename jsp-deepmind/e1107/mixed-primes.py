"""BE 素数样本：只搜 Proth 形式；无包依赖。重检时不必重搜。"""
import math
def gen(n,mode):
    cap=50000
    v=[True]*cap
    ps=[]
    for i in range(2,cap):
        if v[i]:
            ps.append(i)
            for j in range(i*i,cap,i):v[j]=False
    shift=1<<n
    banned=[(p,-pow(shift,-1,p)%p) for p in ps[1:]]
    for a in range(1,2000000,2):
        P=a*shift+1
        if mode and P%9 not in mode:continue
        if any(a%p==f for p,f in banned):continue
        for b in [3,5,7,11,13]:
            y=pow(b,P//2,P)
            if y==P-1:
                print((n,a,b),P.bit_length(),P%9,flush=True);return
            if y!=1:break
    raise ValueError
if __name__=='__main__':
    for n,mode in [(840,[2,5,8]),(841,[4,7]),(1560,None),(3400,None),(3401,None)]:
        gen(n,mode)

