# 局部激活 k 个节点，其他节点送往无穷；检测 p 进赋值
import sys,itertools,math
from fractions import Fraction as F
def vp(a,p):
    if not a:return 999
    j=0
    while a%p==0:
        j+=1;a//=p
    return j
def trial(r,k,p,B,L,unit):
    # 把节点整体乘 p^L，先把矩归一到整数
    scale=p**L
    d=math.lcm(*range(r+1-k,r+2))
    M=[d*(r+1)*scale**j//(r+1-j) for j in range(k+1)]
    D=vp(d,p)
    def mul(f,x):
        return [-x*f[0]]+[a-x*b for a,b in zip(f,f[1:])]+[f[-1]]
    def N(f,u):
        return sum(x*y for x,y in zip(f,M[u:]))
    # 最后一点由 B/A 求出，d_i=[A M(zF_i)-B M(F_i)]/[(A x_i-B)g'(x_i)]
    # 或者全由去掉单点的矩矩阵子式求出
    for xs in itertools.combinations(B,k-1):
        f=[1]; fs=[]
        for x in xs:
            fs=[mul(g,x) for g in fs]+[f]
            f=mul(f,x)
        A=N(f,0)
        if not A:continue
        T=N(f,1)
        ds=[T-x*A for x in xs]
        if not all(ds):continue
        vs=[vp(d,p) for d in ds]
        h=k*vp(A,p)-sum(vs)-D
        if unit and h>=0:continue
        if h<-r+1:continue
        want=h if h<0 else None
        for x,g,v in zip(xs,fs,vs):
            w=T*N(g,0)-A*N(g,1)
            t=vp(w,p)-v-D-sum(vp(x-y,p) for y in xs if x!=y)
            if t>=0:
                if unit or (want and t-want<r):break
            elif want==None:want=t
            elif t!=want:break
        else:
            if want==None or -want>=r:continue
            vals=[vp(T*N(g,0)-A*N(g,1),p)-v-D-sum(vp(x-y,p) for y in xs if x!=y) for x,g,v in zip(xs,fs,vs)]+[h]
            if all(t==want or t-want>=r for t in vals):
                yield -want,tuple(F(x,scale) for x in xs)+(F(T,A*scale),),vals
def test(r,p,kmax,n,verbose=0):
    miss=set(range(1,r))
    active={}
    for k in range(2,min(r,kmax)+1):
        for L in range(0,4):
            m=p**L
            B=list(dict.fromkeys(z for j in range(n+1) for i in [j,-j] for z in [i*m,i]))
            B=B[:n+2]
            for e,xs,vs in trial(r,k,p,B,L,False):
                if e in miss:
                    if verbose:print(r,p,e,k,','.join(map(str,xs)),','.join(map(str,vs)),flush=True)
                    miss.remove(e);active[e]=k
                if not miss:break
            if not miss:break
        if not miss:break
    print(r,p,'ok',','.join(str(e)+':'+str(k) for e,k in sorted(active.items())),'miss',','.join(map(str,sorted(miss))),flush=True)
if __name__=='__main__':
    low,high,kmax,n,verbose,*ps=map(int,sys.argv[1:])
    for r in range(low,high+1):
        for p in ps:test(r,p,kmax,n,verbose)
