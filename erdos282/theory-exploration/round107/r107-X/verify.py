# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


"""Independent r=4 check; no Laurent or inverse-series filter."""
from itertools import product

p=7

def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]=(c[i+j]+x*y)%p
    return c

def rootratio(a,b,r):
    # lexicographic high coefficients in descending order
    z=[1]
    assert a[0]==b[0]
    for k in range(1,r+1):
        t=mul(mul(z,z),b)
        z.append(((a[k] if k<len(a) else 0)-(t[k] if k<len(t) else 0))*pow(2*b[0],-1,p)%p)
    return z

def sub(a,b):
    assert len(a)==len(b)
    return [(x-y)%p for x,y in zip(a,b)]

def ev(a,x):
    y=0
    for v in a:y=(x*y+v)%p
    return y

def comp(a,b):
    c=[a[0]]
    for v in a[1:]:
        c=mul(c,b)
        c[-1]=(c[-1]+v)%p
    return c

def check(e):
    R=[1,0,e]
    stats=[0,0,0]
    for tail in product(range(p),repeat=4):
        N=[1,*tail]
        A=mul(R,mul(N,N))
        S=rootratio(A,[1],5)
        rem=[0,0]
        for s in S:rem=[rem[1],(s-e*rem[0])%p]
        if rem==[0,0] or (rem[0] and ev(R,(-rem[1]*pow(rem[0],-1,p))%p)==0):continue
        V=sub(A,mul(S,S))[6:]
        v=V[0]
        if v not in (1,2,4):continue
        stats[0]+=1
        SN=mul(S,N)
        a=[v*x%p for x in mul(SN,SN)]
        U=rootratio(a,V,7)
        W=sub(mul(V,mul(U,U)),a)
        if any(W[:10]) or not W[10]:continue
        stats[1]+=1
        W=W[10:]
        B=mul(SN,U)
        for h in range(1,p):
            lam=W[0]*pow(h,8,p)%p
            for tail in product(range(p),repeat=3):
                G=[h,*tail]
                if any((ev(W,x)*ev(S,ev(G,x))**2-lam*ev(R,ev(G,x))*ev(B,x)**2)%p for x in range(p)):continue
                lhs=mul(W,mul(comp(S,G),comp(S,G)))
                rhs=mul(comp(R,G),mul(B,B))
                if lhs==[lam*x%p for x in rhs]:stats[2]+=1
    print('mod=7 r=4 e=',e,' counts',stats)
    return stats

if __name__=='__main__':
    assert check(1)==[1008,23,0]
    assert check(6)==[756,6,0]
