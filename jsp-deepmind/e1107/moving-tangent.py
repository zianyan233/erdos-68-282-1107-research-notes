"""变切点的精确实证；浮点只用于选取初始实扇区，结论靠整式及 Lucas。"""
import json,sys,math,random,runpy
from pathlib import Path
P=runpy.run_path('conic-primes.py')
prove=P['prove']
cases=[
 (7,1,65882,90271,40049),
 (23,22,15,8,7),
 (53,52,35,18,17),
 (77,76,51,26,25),
 (95,94,63,32,31),
 (1967,1966,1311,656,655),
 (2039,2038,1359,680,679)
]
def target(m,H,K):
    h=H/K;D=m+h**3;b=D/h**2
    equal=h**3<m/3
    if not equal:lam=(m/h**2-m**(1/3))*.5
    lo=h/b if equal else h/(b-lam)
    hi=1
    for _ in range(80):
        t=(lo+hi)/2
        S=b*t-h
        x=S/3 if equal else lam*t/2
        v=2*x**3+(S-2*x)**3+D*(1-t)**3
        if v<m:lo=t
        else:hi=t
    return 2*x/t,(S-x)/t,equal
def search(data):
    m,C,H,U,K=data
    assert H**3+m*K**3==C*U**3 and H**3<m*K**3
    A=-H**3;B=C*U**3
    assert math.gcd(K,6*C*m)==1
    d=H**2*K
    lam,v,equal=target(m,H,K)
    M=C//math.gcd(U,C)
    inv=pow(K,-1,M)
    gen=random.Random(123*m)
    stats=[0]*6
    for j in range(1,700000):
        r=gen.randrange(1,80)
        E=max(1, round(H*H*lam*(1+gen.uniform(-.004,.004))))
        e=K*E
        T=round(H*H*v*r*(1+gen.uniform(-.004,.004)))
        z0=((2*(A+B)-e)*r*inv)%M
        s=K*(T+(z0-T+M//2)%M-M//2)
        if 3*e>=2*(A+B):continue
        stats[0]+=1
        Q=3*e*s*(s-(2*B-e)*r)+B*(B+A)*(B-A)*r*r
        G=3*A*(2*e*s-B*(A+B)*r)
        S=A*Q+B*r*G
        X=S-s*G; Y=(e*r+s)*G-S; Z=S-e*r*G; W=Q-r*G
        assert Q>0 and S==X+Y+Z
        if min(X,Y,Z,W)<=0:continue
        stats[1]+=1
        assert X%(d*K*K)==Y%(d*K*K)==Z%(d*K*K)==0
        assert U*W%(C*K**3)==0 and Q%(K*K)==0
        R=[X//d,Y//d,Z//d,U*W//(C*K)]
        c=math.gcd(Q,*R)
        p=Q//c
        x,y,z,t=[u//c for u in R]
        old=4 if m==7 else C*C
        if p<=m or x+y+z+old*t==m*p:continue
        if len(set([x,y,z]))<3:continue
        if equal and 10*max(x,y,z)>11*min(x,y,z):continue
        stats[2]+=1
        if not P['quick'](p):continue
        stats[3]+=1
        if not prove(p):continue
        assert x**3+y**3+z**3+C**4*t**3==m*p**3
        assert H**2*K*(x+y+z)+U**2*C*C*K*t==m*K**3*p
        print(m,'p',p,'values',x,y,z,t,'share fractions',
         [round(n/(p**3*m),8) for n in (x**3,y**3,z**3,C**4*t**3)],'tries',j,'screen counts',*stats[:4],flush=True)
        return [m,C,H,U,K,p,x,y,z,t,c,e,s,r]
    print(data,'fail',stats,flush=True)
    return None
if __name__=='__main__':
    outs=[]
    for case in cases:
        if len(sys.argv)>1 and case[0] not in map(int,sys.argv[1:]):continue
        row=search(case)
        if row:outs.append(row)
    used=set()
    def mark(p):
        if p in used:return
        used.add(p)
        for v in P['proof'][p][1]:mark(v)
    for row in outs:mark(row[5])
    out=dict(rows=outs,primes={p:P['proof'][p] for p in sorted(used)})
    Path('moving-tangent.json').write_text(json.dumps(out,indent=1)+'\n')
    print('verified witnesses',len(outs),'Lucas nodes',len(used))

