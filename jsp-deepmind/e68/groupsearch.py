"""各 m/(j!)^k 按同一有理值收集，x 非整数按值降序增行。"""
from math import factorial,gcd
from fractions import Fraction
from collections import defaultdict

def atoms(x):
    n,a=2,2
    while a<=x:
        t=a
        while t<=x:
            yield t
            t*=a
        n+=1;a*=n

def test(M,f=1,lower=1,detail=False):
    g=defaultdict(list)
    for u in atoms(M*f):
        for m in range((u+f-1)//f,M+1):
            if m%u:
                d=gcd(m,u)
                g[(m//d,u//d)].append(m)
    piv={};iso=0
    for a,b in sorted(g,key=lambda z:Fraction(*z),reverse=True):
        row={m:1 for m in g[a,b] if m>=lower}
        if len(row)==1:iso+=1
        while row:
            h=max(row)
            if h not in piv:
                piv[h]=row;break
            c=row[h];v=piv[h];d=v[h]
            if d!=1:row={k:z*d for k,z in row.items()}
            for k,z in v.items():
                row[k]=row.get(k,0)-c*z
                if not row[k]:del row[k]
            if c!=1 or d!=1:
                t=gcd(*row.values()) if row else 1
                if t>1:row={k:z//t for k,z in row.items()}
    free=[h for h in range(lower,M+1) if h not in piv]
    print(M,f,lower,len(g),iso,len(free),free[-15:])
    if detail:
        for m in free[-5:]:
            sol={m:1}
            for h,v in sorted(piv.items()):
                z=sum(z*sol.get(k,0) for k,z in v.items() if k!=h)
                if z:sol[h]=Fraction(-z,v[h])
            print('  null',m,len(sol),sorted(sol.items())[-30:])
    return piv
if __name__=='__main__':
    for M in (100,1000,10000):
        for f in (1,2,3):
            test(M,f,1,M==1000)
