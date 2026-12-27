"""检查改符号与 3 分母的常和族。"""
import runpy,sys,math
from fractions import Fraction
lib=runpy.run_path('even-six.py')
curve,quad=lib['curve'],lib['quad']
todo=set(lib['gaps'])
for fn in ['even-six.log','even-six-rat.log']:
    for line in open(fn):
        if not line.startswith('#'):todo.discard(int(line.split()[0]))
def tryone(m,a,b,u,v):
    k=m*v-u*a**3
    if k==0 or u*b**3==k:return
    N=k+u*a*b*b
    if not N:return
    J=u*a*a*b-k
    E=u*b**3-k
    # R=J/N-(E/N)*T². 正区间由四个二次根截取
    polys=[(b*E,0,a*N-b*J),(-E,0,J+N),(-E,N,J),(-E,-N,J)]
    ws=[u,k,E,E]
    pts=[0.0,6.0]
    for A,B,C in polys:
        disc=B*B-4*A*C
        if disc>=0:
            for s in (1,-1):
                t=(-B+s*math.sqrt(disc))/(2*A)
                if 0<t<6:pts.append(t)
    pts.sort()
    if not any(all(w*quad(q,(l+r)/2)*N>0 for q,w in zip(polys,ws)) for l,r in zip(pts,pts[1:])):return
    return curve(m,a,b,Fraction(u,v))
def search(B):
    for a,b in sorted(((a,b) for a in range(-B,B+1) for b in range(1,B+1)
                    if math.gcd(a,b)==1 and a and a+b),key=lambda t:sum(map(abs,t))):
        v=abs(a+b)
        if not v%3:v*=3
        elif a>0:continue
        for m in sorted(todo):
            if a>0: ran=range(1,(m*v-1)//a**3+1)
            elif -a>b:ran=range(-1,-(m*v-1)//(-a**3-b**3),-1)
            else:ran=range(-(m*v-1)//(-a**3)+1,(m*v-1)//(a**3+b**3)+1)
            for j in ran:
                if not j:continue
                if a>0 and j%3==0:continue
                ans=tryone(m,a,b,j,v)
                if ans:
                    print(*ans,flush=True)
                    todo.remove(m);break
    print('# 未命中',*sorted(todo))
if __name__=='__main__':search(int(sys.argv[1]))
