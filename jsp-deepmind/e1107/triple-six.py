"""另一条六次常和：三个不同斜率和一个六次单项。"""
from fractions import Fraction
import sys,runpy,math,itertools
lib=runpy.run_path('even-six.py')
facts,quad,atprime=lib['facts'],lib['quad'],lib['atprime']
def solve(m,ws,B,co):
    # y4=m*T^6/B³. 三根为 m(wj+wk)/(B^4∆i)·(wiT²+BT−Bwi)^3
    polys=[(w,B,-B*w) for w in ws]+[(1,0,0)]
    cf=[m*a for a in co]+[Fraction(m,B**3)]
    ps=set()
    for d in cf:ps.update(facts(d.numerator));ps.update(facts(d.denominator))
    U=0;M=1
    for p in sorted(ps):
        ex=[facts(d.numerator).get(p,0)-facts(d.denominator).get(p,0) for d in cf]
        ans=atprime(p,ex,polys)
        if ans is None:return
        x,P=ans
        U+=M*((x-U)*pow(M,-1,P)%P)
        M*=P
    lo=ws[0] if co[1]<0 else ws[1]
    hi=ws[1] if co[1]<0 else ws[2]
    z=(lo+hi)*.5
    if not z:z=(lo+z)*.5
    t=2*z/(1+math.sqrt(1+4*z*z/B))
    s=Fraction(round(t*10**8),10**8).limit_denominator(100000)
    assert all(d*quad(q,s)>0 for q,d in zip(polys,cf))
    return (m,*ws,U,M,s.numerator,s.denominator)
def run(todo,R):
    for a in range(1,R+1):
        for c in range(1,a):
            for b in range(-c+1,c):
                if math.gcd(math.gcd(a,b),c)!=1:continue
                B=a*c+a*b-b*c
                if B<=0:continue
                ws=(-a,b,c)
                co=[Fraction(b+c,B**4*(a+b)*(a+c)),Fraction(a-c,B**4*(a+b)*(c-b)),Fraction(b-a,B**4*(a+c)*(c-b))]
                for m in sorted(todo):
                    ans=solve(m,ws,B,co)
                    if ans:
                        print(*ans,flush=True)
                        todo.remove(m)
                if not todo:return
    print('# 未命中',*sorted(todo))
if __name__=='__main__':run(set(map(int,sys.argv[2:])),int(sys.argv[1]))
