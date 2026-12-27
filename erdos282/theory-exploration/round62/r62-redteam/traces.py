# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Generate variable w progressions; reconstruct the *actual* choices from
the reduced start. Check local denominator accounting also at cancellation ties."""
from math import gcd,isqrt,lcm
from fractions import Fraction as R
from collections import Counter
if not __debug__:raise RuntimeError
c=Counter()
def root(S):
    return isqrt((S.denominator-1)//S.numerator)+1
for w in range(1,13):
    mod=w**5
    for i in range(1,55):
        X=1+(i*i+11)%(2*w*w)
        Y=1+(17*i+6)%(2*w**3)
        if i>45:X=Y=w*(i-45) if i-45<=2*w else w
        d=gcd(mod,X)
        if d!=gcd(mod,Y):continue
        # Invert psi by lifting one base-w digit at a time on units,
        # starting from a ratio lifted to a unit mod w^5.
        h=mod//d
        s=(Y//d)*pow(X//d,-1,h)%h
        s=next(j for j in range(s,s+mod,h) if gcd(w,j)==1)
        u=s
        for _ in range(4):
            u=(s+w*w*pow(u,-1,mod)+w**4*pow(u,-3,mod))%mod
        t=u+(230+i)*mod
        def data(t):
            j=R(X,w*w);G=R(Y,w**3);A=R(t,w)
            F=A*j-G;n=A*F-j;m=A*n-F
            assert n.denominator==m.denominator==1
            return int(n),int(m)
        n,m=data(t)
        for k in (1,2,23):
            _,m1=data(t+k*mod)
            assert (m1-m-k*t*t*X)%w==0
        assert gcd(X,Y)%gcd(n,m)==0 and gcd(n,w)==gcd(X,w)
        S=R(t,w*n*m)
        assert root(S)==n
        T=S-R(1,n*n)
        assert root(T)==m
        T-=R(1,m*m)
        z=w*(n*m)**2*T
        assert z.denominator==1 and z>0
        z=int(z)
        assert gcd(z,n*m)<=gcd(n,w)*gcd(m,w)*gcd(n,m)**4
        assert gcd(z,w)==gcd(n*m,w)
        raw=w*(n*m)**2
        loss=gcd(z,raw)
        assert loss*T.denominator==raw
        c['starts']+=1
        c['nontrivial initial loss']+=int(loss>1)
        c['shared classes']+=int(d>1)
        P=1
        for step in range(3):
            if not T:break
            a=root(T);b=T.denominator
            T-=R(1,a*a)
            g=b*a*a//T.denominator
            f=gcd(a,w*n*m*P)
            assert g<=gcd(b,a*a)**2<=f**4
            c['wrong unsquared bound fails']+=int(g>gcd(a,b)**2)
            loss*=g;P*=a
            assert loss*T.denominator==w*(n*m*P)**2
            c['actual choices']+=1
# Small tie example: 1/25 - 1/25 loses 625 out of a raw 625.
assert gcd(5,25)**2 < 625 == gcd(25,25)**2
assert c['shared classes'] and c['wrong unsquared bound fails']
print(c)
