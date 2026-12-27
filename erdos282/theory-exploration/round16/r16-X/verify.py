# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Exact LCM and local sign checks; no test of a subpower limit."""
from math import gcd, lcm, isqrt, prod
if not __debug__:raise RuntimeError('assertions required')
def rows(m,v,depth):
    w=[]
    for _ in range(depth):
        n=isqrt((m*m-1)//v)+1
        if n*n*v==m*m:break
        assert (n-1)**2*v<m*m<n*n*v
        g=gcd(n,m);s,t=m//g,n//g
        w.append((m,v,n,s,t))
        m=lcm(m,n);v=v*t*t-s*s
    return w
def square(x):return isqrt(x)**2==x
def factors(n):
    p=2
    while p*p<=n:
        if n%p==0:
            z=1
            while n%p==0:n//=p;z*=p
            yield p,z
        p+=1
    if n>1:yield n,n
def local(x,p):
    sign=1
    while x%p==0:x//=p;sign*=-1
    return sign==1 and (x%8==1 if p==2 else pow(x,(p-1)//2,p)==1)
def parts(n,vals):
    return prod(q for p,q in factors(n) if all(local(v,p) for v in vals))
def tri(w):
    (m,a,n,s,t),(l,b,r,h,k),(_,c,*_)=w[:3]
    if not square(a*b*c) or any(square(x) for x in (a,b,c)):return False
    F=parts(l,(a,b,c))
    signed=prod(q for p,q in factors(gcd(t,h)) if (p==2 or p%4==3) and local(-b,p) and local(-c,p))
    G=gcd(s*t,h)
    keep=prod(q for p,q in factors(G) if local(b*c,p) and local(a*c if s%p==0 else -c,p))
    assert F*signed%keep==0 and (4*c)%((G//keep)**2)==0
    assert r<10*(m//s*keep)**2
    return True
def check(w):
    c=0
    for j in range(1,len(w)-1):
        m,v,n,s,t=w[j]
        if not square(v*w[j+1][1]):continue
        P=prod(a[4] for a in w[:j] if square(a[1]*v))
        if P==1:continue
        c+=1
        E=lcm(s,P);T=w[j+1][3]
        assert m%E==0 and w[j+1][0]%lcm(E*t,T)==0
        assert (gcd(P,T)*gcd(s,T)*gcd(t,T))%gcd(E*t,T)==0
    return c
if __name__=='__main__':
    count=matches=triangles=cycles=generic=0
    examples=[]
    for M in range(12,721):
        for V in range(2,min(180,(M*M-1)//49)+1):
            w=rows(M,V,5);count+=1
            matches+=check(w)
            if M<110 and len(w)>=4:
                S=[r[3] for r in w[:3]]
                U=[w[i][1]*w[i+1][1] for i in range(3)]
                E=prod(q for p,q in factors(w[2][0]) if sum(local(u,p) for u in U)>=2)
                bad=[s//parts(s,(u,)) for s,u in zip(S,U)]
                assert all(4*w[i+1][1]%(d*d)==0 for i,d in enumerate(bad))
                assert prod(S)<=w[2][0]*E**2*prod(bad)
                generic+=1
            if len(w)<3 or not tri(w):continue
            triangles+=1
            if len(w)>=4 and square(V*w[3][1]):
                cycles+=1
                a,b,c=[r[1] for r in w[:3]]
                F=parts(w[2][0],(a,b,c))
                S=[r[3] for r in w[:3]]
                bad=[s//parts(s,(w[i][1]*w[i+1][1],)) for i,s in enumerate(S)]
                assert all(4*w[i+1][1]%(d*d)==0 for i,d in enumerate(bad))
                assert prod(S)<=w[2][0]*F**2*prod(bad)
                if len(examples)<2:examples.append((M,V,[r[1] for r in w[:4]],F))
    print('histories, match ledgers with older purchase, triangles, cycles:',count,matches,triangles,cycles)
    print('general three-debit checks:',generic)
    if examples:print(examples)
    assert triangles>0 and matches>0 and generic>0
    for m,v in [(3381,8),(4326,2),(440,445),(1090,109)]:
        w=rows(m,v,4)
        assert tri(w)
        print("triangle",m,[x[1] for x in w],"next returns?",square(w[0][1]*w[3][1]))
    print('PASS: finite divisibility tests')
