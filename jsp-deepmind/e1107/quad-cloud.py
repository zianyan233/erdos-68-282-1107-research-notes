"""广义 Lagrange 曲线：由无穷处斜率和四项权反解二次根，检查原义满性。
所有输出均需再生成整数等式核验。Local 标记为 False 仍可能是搜索裁剪。"""
import math,sys,itertools,runpy,collections
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt,gcd,lcm,prod
d=runpy.run_path('tiny-rows.py')
lib=d['lib']
quad,vp,facts,reduce_step=lib['quad'],lib['vp'],lib['facts'],d['reduce_step']
def orient(ws):
    P=prod(i-j for i,j in itertools.combinations(ws,2))
    S=sum(i*j for i,j in itertools.combinations(ws,2))
    T=sum(ws)
    nums=[S-i*(T-i) for i in ws]
    D=prod(nums)
    if D<=0 or isqrt(D)**2!=D:return
    c=[k*P//prod(i-j for j in ws if j!=i) for i,k in zip(ws,nums)]
    g=gcd(*c)
    c=[v//g for v in c]
    a,b,z,t=c
    if z+t==0:
        # 交换第 2、4 项；必要时先交换第 1、4 项
        j=next(i for i in range(2) if c[i]+z)
        c[j],c[3]=c[3],c[j]
        ws=list(ws);ws[j],ws[3]=ws[3],ws[j]
        a,b,z,t=c
    for sign in [-1,1]:
        root=Q(-b*z+sign*isqrt(a*b*z*t),z*(z+t))
        s=[0,1,root,-(b+z*root)/t]
        D=sum(k*x*w*w for k,w,x in zip(c,ws,s))
        m=sum(k*x**3 for k,x in zip(c,s))
        if not D or not m:continue
        L=[-sum(k*w*x**j for k,w,x in zip(c,ws,s))/D*(2 if j==1 else 1) for j in range(3)]
        assert L[0]
        f=[(w*L[0],1+w*L[1],x+w*L[2]) for x,w in zip(s,ws)]
        yield normalize(f,[k/m for k in c])
def normalize(ps,cf):
    p=[];w=[]
    for q,c in zip(ps,cf):
        h=lcm(*(x.denominator for x in q))
        z=[int(x*h) for x in q]
        a=gcd(*z)*(1 if c>0 else -1)
        p.append(tuple(x//a for x in z))
        w.append(c*Q(a,h)**3)
    return p,w
def real(p):
    pts=[-10**12,10**12]
    for a,b,c in p:
        if not a:
            if b:pts.append(-c/b)
            continue
        D=b*b-4*a*c
        if D>=0:
            for s in [-1,1]:pts.append((-b+s*math.sqrt(D))/(2*a))
    pts.sort()
    for u,v in zip(pts,pts[1:]):
        if u<v and all(quad(f,(u+v)*.5)>0 for f in p):
            t=Q((u+v)*.5)
            if all(quad(f,t)>0 for f in p):return t
def locally(p,ex,polys):
    # 同时考虑有理参数的有限极点。
    a=100
    for (x,y,z),e in zip(polys,ex):
        if x:
            s=vp(x,p)
            a=min(a,max(s-vp(y,p),(s-vp(z,p))//2,(e+3*s)//6))
        elif y:
            s=vp(y,p);a=min(a,max(s-vp(z,p),(e+3*s)//3))
    a=max(0,a)
    def dive(ee,qs,x,P):
        # t=x+P*y；余式均已去公共 p 因子
        bad=[]
        for e,q in zip(ee,qs):
            if e>=3:continue
            A,B,C=q
            if not(A%p or B%p):
                if e:return
                continue
            if e:bad.append(q)
        for y in (range(p) if bad or any(e<3 for e in ee) else [0]):
            if any(quad(f,y)%p for f in bad):continue
            ok=True;nx=[];nq=[];stop=True
            for e,(A,B,C) in zip(ee,qs):
                k=quad((A,B,C),y)
                if (e>=3) or (e==0 and k%p):continue
                q1=A*p*p,(2*A*y+B)*p,k
                v=min(vp(j,p) for j in q1)
                if e+3*v<3:
                    if v==0 and e:ok=False;break
                    nx.append(e+3*v);nq.append(tuple(j//(p**v) for j in q1));stop=False
            if not ok:continue
            if stop:return x+y*P,P*p
            ans=dive(nx,nq,x+y*P,P*p)
            if ans:return ans
    q0=[];e0=[];g=p**a
    for (x,y,z),e in zip(polys,ex):
        v=min(vp(x,p),vp(y,p)+a,vp(z,p)+2*a)
        q0.append((x//p**v,y*g//p**v,z*g*g//p**v))
        e0.append(e+3*v-6*a)
    ans=dive(e0,q0,0,1)
    if ans:return *ans,g
small=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,69,71,73,79,83,89,97]
small.remove(69)
def matches(ps,ws,t,todo,cnt):
    pp=set(small)
    for m in todo:pp.update(facts(m))
    cand={m:[] for m in todo}
    def check(p):
        nonlocal cand
        base=[vp(c.numerator,p)-vp(c.denominator,p) for c in ws]
        sol={}
        for m in list(cand):
            h=vp(m,p)
            if h not in sol:
                e=[k+h for k in base]
                sol[h]=(0,1,1) if all(not i or i>=3 for i in e) else locally(p,e,ps)
            if sol[h]:
                if sol[h][1]>1:cand[m].append(sol[h])
            else:del cand[m]
        return cand
    for p in sorted(pp):
        if not check(p):cnt[p]+=1;return
    more=set()
    for x in ws:
        for k in (x.numerator,x.denominator):
            for p in pp:
                while not k%p:k//=p
            if k>10**15:cnt['cut']+=1;return
            more.update(facts(k))
    for p in sorted(more):
        if p>20000:cnt['large']+=1;return
        if not check(p):cnt['bad']+=1;return
    for m,S in cand.items():
        D=prod(s[2] for s in S)
        U=0;M=1
        for r,P,g in S:
            U+=M*((r*(D//g)-U)*pow(M,-1,P)%P);M*=P
        pol=[(x,y*D,z*D*D) for x,y,z in ps]
        wt=[c*m/D**6 for c in ws]
        yield reduce_step(m,pol,wt,U,M,t*D)
def gen(R):
    for u in range(1,R+1):
        for a in range(-u,0):
            for b,c in itertools.combinations(range(a+1,u),2):
                if gcd(a,b,c,u)!=1 or (a==-u and b==-c):continue
                if a==-u and b<-c:continue
                yield (a,b,c,u)
def scan(g,todo):
    cnt=collections.Counter()
    for ws in g:
        for ps,w in orient(ws):
            cnt['forms']+=1
            t=real(ps)
            if t is None:continue
            cnt['real']+=1
            assert sum(quad(q,t)**3*c for q,c in zip(ps,w))==1
            for sol in matches(ps,w,t,todo,cnt):
                print('hit',ws,sol,flush=True);todo.remove(sol[0])
                if not todo:return
    print('#',cnt)
    print('# 未命中',*sorted(todo))
if __name__=='__main__':scan(gen(int(sys.argv[1])),set(map(int,sys.argv[2:])))
