"""四个线性项均非零，但二次方向有一个重值。"""
import sys,runpy,itertools,math,collections
from fractions import Fraction as Q
lib=runpy.run_path('quad-cloud.py')
matches,normalize,real=lib['matches'],lib['normalize'],lib['real']
def form(b,r):
    if b in (0,1,-1,-2,Q(-1,2)):return
    u=(2*b+1)/(b**3*(b+2))
    if r in (0,1,u):return
    D=r*r-2*u*r+u
    if not D:return
    ws=[1,1,b,-b/(b+1)]
    c=[u*(1-u)/D,(r-u)**2/D,-u,u-1]
    s=[r,u*(r-1)/(r-u),1,0]
    Z=sum(k*x*w*w for k,w,x in zip(c,ws,s))
    m=u*(1-u)*r*(r-1)/(r-u)
    if not Z:return
    L=[-sum(k*w*x**j for k,w,x in zip(c,ws,s))/Z*(2 if j==1 else 1) for j in range(3)]
    f=[(w*L[0],1+w*L[1],x+w*L[2]) for x,w in zip(s,ws)]
    return normalize(f,[k/m for k in c])
def small(N):
    for k in range(1,N+1):
        for i in range(1,k+1):
            if math.gcd(i,k)!=1:continue
            for t in (Q(i,k),Q(k,i)) if i!=k else (Q(1),):yield t;yield -t
def scan(R,S,todo):
    cnt=collections.Counter()
    for b in small(R):
        if b<=-1 or b<=0 and b>Q(-1,2):continue
        u=(2*b+1)/(b**3*(b+2))
        seen=set()
        for h in small(S):
            for r in (h,u*h,1+(1-u)*h,u+h):
                if r in (0,1,u) or r in seen:continue
                f=form(b,r)
                if f is None:continue
                seen.update([r,u*(r-1)/(r-u)])
                ps,w=f
                cnt['forms']+=1
                t=real(ps)
                if t is None:continue
                cnt['real']+=1
                assert sum(quad(q,t)**3*c for q,c in zip(ps,w))==1
                for sol in matches(ps,w,t,todo,cnt):
                    print('hit',b,r,sol,flush=True);todo.remove(sol[0])
                    if not todo:return
    print('#',cnt)
    print('# 未命中',*sorted(todo))
quad=lib['quad']
if __name__=='__main__':scan(int(sys.argv[1]),int(sys.argv[2]),set(map(int,sys.argv[3:])))
