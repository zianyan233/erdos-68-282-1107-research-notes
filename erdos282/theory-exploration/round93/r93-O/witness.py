# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent residue search and forward replay of switching words."""
from math import gcd,prod

R=157
E=313
P_RULE=(1,3,3,5,5,1,1,3,3,5,5,1)
Q_RULE=(3,1,5,1,7,3,1,5,1,7)


def trial_gaps():
    for p in (11,13,17,R,E):
        assert all(p%j for j in range(2,p))
    assert all(pow(a,(R-1)//2,R)==1 for a in (-1,3,11,13,17))
    assert all(pow(a,(E-1)//2,E)==1 for a in (-1,2,3,11,R))
    for u in range(60):
        for p,k,t in [
                (13,2,17*11**P_RULE[u%12]*pow(2,-u,13)%13),
                (11,1,17*13**Q_RULE[u%10]*pow(2,-u-1,11)%11)]:
            ok=[]
            for s in range(1,p):
                w=s*(s+t)%p
                z=w*(w+k)*pow(t,-1,p)%p
                if (z*z+2*k)%p==0 and (2*s+t)%p and (2*w+k)%p:
                    ok.append(s)
            assert ok
        H=2**(u+1)
        X=17**(10-u%10)*13
        Z=17**(10-u%10)*13**10
        Y=2**(u+13)*11**12
        assert (X-H)%11==(3*Z-7*H)%11==(Y-H)%13==0
        assert (H*(H+X)*pow(H,-1,11)-2*H)%11==0
        assert ((2*H)**2*pow(X,-1,11)+3*Z)%11==0
    print('residue schedule: all 60 phases')


def maxima(X,records):
    x,p,a,da,q,b,db=records
    z=x*p**a*q**b
    A=p**da;B=q**db
    best=0
    j=0
    while z*B<X:z*=B;j+=1
    while z<X:
        best=max(best,z)
        z*=A
        while z>=X and j:z//=B;j-=1
    return best


def word(K,L,J):
    F=R**60 if K>=4 else 1
    G=E**60 if K>=5 else 1
    for t in range(300,6000):
        H=[F*2**t]
        for i in range(L+1):
            u=t+i
            D=F*2**u
            P=maxima(2*D,(G,17,1,12,11,P_RULE[u%12],12))
            Q=maxima(4*D,(G,17,1,10,13,Q_RULE[u%10],10))
            if P<=D or (i<L and Q<=D):break
            H.extend([P,2*D])
            if i<L:H.extend([Q,2*D])
        else:
            A=10-u%10
            X=maxima(4*D,(G,17,A,10,13,1,10))
            if X<=D:continue
            H.append(X);fees=[1]*(len(H)-1)
            for i in range(J):
                Y=maxima(2*H[-1],(F,2,3+(u-2)%12,12,11,12,12) if i==0
                         else (F,2,3+(u+i)%2,2,11,2-i%2,2))
                Z=maxima((2*Y+2)//3,(G,17,A,10,13,10,10) if i==0
                         else (G,17,A,10,13,2-i%2,2))
                if not Z:break
                H.extend([Y,Z]);fees.extend([1,3])
            else:
                assert all(x>1 and 0<g*y<2*x and gcd(x,y)==1 and (x+y)%2
                           for x,y,g in zip(H,H[1:],fees))
                return t,H,fees
    raise ValueError((K,L,J))


def local(H,fees,p):
    # DP at first digit of each odd prime, using no precomputed witness.
    C=list(zip(H,H[1:],fees))
    if p!=2:
        allowed=set(range(1,p))
        profiles=[]
        for x,y,g in reversed(C):
            prof={}
            for b in range(1,p):
                if (2*b+g*y)%p==0:continue
                D=b*(b+g*y)%p
                if x%p==0:
                    if D==0:prof[b]=min(allowed)
                else:
                    r=D*pow(x*g,-1,p)%p
                    if r in allowed:prof[b]=r
            assert prof
            profiles.append(prof)
            allowed=set(prof)
        branch=[min(allowed)]
        for prof in reversed(profiles):branch.append(prof[branch[-1]])
        b=branch.pop()
    else:b=1
    m=p if p!=2 else 8
    for x,y,g in reversed(C):
        a=x
        while a%p==0:a//=p;m*=p
        target=x*g*b
        if p==2 and x%2:
            target+=(g*y//2)**2
            assert target%8==1
            z=1;k=8
            while k<m:
                a=min(k//4,m//k)
                z+=k//2*(((target-z*z)//k)*pow(z,-1,a)%a)
                k*=a
            v=(z-g*y//2)%m
        else:
            v=1 if p==2 else branch.pop()
            k=p
            while k<m:
                r=(target-v*(v+g*y))//k
                a=min(k,m//k)
                v+=k*(r*pow(2*v+g*y,-1,a)%a)
                k*=a
        assert v%p and (v*(v+g*y)-g*x*b)%m==0
        b=v
    return b,m


def check(K,L,J,replay):
    t,H,fees=word(K,L,J)
    S=[2,11,13,17,R,E][:K+1]
    b=0;m=9
    for p in S:
        v,k=local(H,fees,p)
        b+=m*((v-b)*pow(m,-1,k)%k)
        m*=k
    assert m==36*prod(S)*prod(H[:-1])
    if b<=3*H[0]:b+=m
    seed=b
    # Away from three: direct forward unit conditions with a shrinking modulus.
    # At three: v3(b)>=2 is preserved when g=1 or 3 and 3 does not divide xy.
    assert b%9==0
    m//=9
    for x,y,g in zip(H,H[1:],fees):
        assert (x-b)%(2*x)==g*y and gcd(b,prod(S))==1
        assert x*y%3 and g in (1,3)
        m//=x
        b=b*((b+g*y)//x)*pow(g,-1,m)%m
    assert gcd(b,prod(S))==1
    msg=['K',K,'L',L,'J',J,'u0',t,'seed bits',seed.bit_length()]
    if replay:
        x,b=H[0],seed
        for y,g in zip(H[1:],fees):
            a=(b+x-1)//x
            a+=1-a%2
            assert b>3*x and b%9==0
            r=x*a-b
            b*=a
            f=gcd(r,b)
            x=r//f;b//=f
            assert (x,f)==(y,g)
        msg+=['full replay rows',len(fees),'final bits',b.bit_length()]
    else:msg+=['modular rows',len(fees)]
    print(*msg)


if __name__=='__main__':
    trial_gaps()
    for k in (3,4,5):
        check(k,1,2,True)
        check(k,1,16,False)

