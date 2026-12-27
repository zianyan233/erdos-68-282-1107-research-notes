# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""R7-G. Exact, standalone checks. Rows are (reduced head, raw gap, fee)."""
from fractions import Fraction as Q
from math import gcd

if not __debug__:
    raise RuntimeError("Assertions required")

PZ = tuple((i, i+1, 7 if i == 6 else 1) for i in range(1, 7))
G7 = ((1,3,1), (3,5,5), (1,2,2), (1,1,1), (1,6,2), (3,7,1), (7,37,37))
ODD = ((26,43,1), (43,78,3))
A0 = (8,11,16,13,16,11,8,13)
LOW = tuple((m,n,1) for m,n in zip(A0,A0[1:]+A0[:1]))


def v(n,p):
    assert n
    j = 0
    while n % p == 0:
        j += 1
        n //= p
    return j


def mod(z,M):
    z = Q(z)
    return z.numerator * pow(z.denominator,-1,M) % M


class Poly:
    """Dense Q[T], constant first."""
    def __init__(self, x):
        if isinstance(x, Poly):
            self.c = x.c
            return
        a = list(map(Q, x if isinstance(x,(list,tuple)) else [x]))
        while len(a)>1 and a[-1]==0:
            a.pop()
        self.c = tuple(a)

    def __eq__(self,y):
        return self.c == Poly(y).c

    def __add__(self,y):
        a,b = self.c,Poly(y).c
        n = max(len(a),len(b))
        return Poly([x+y for x,y in zip(a+(0,)*(n-len(a)),b+(0,)*(n-len(b)))])

    __radd__ = __add__

    def __neg__(self):
        return Poly([-x for x in self.c])

    def __sub__(self,y):
        return self + (-Poly(y))

    def __mul__(self,y):
        b = Poly(y).c
        out = [Q(0)]*(len(self.c)+len(b)-1)
        for i,x in enumerate(self.c):
            for j,z in enumerate(b):
                out[i+j] += x*z
        return Poly(out)

    __rmul__ = __mul__

    def __truediv__(self,d):
        return self*Q(1,d)

    def integer(self):
        assert all(x.denominator==1 for x in self.c)
        return self

    def red(self,p):
        return Poly([mod(x,p) for x in self.c])


X = Poly([0,1])


def pau(c):
    u = c*c*(36*c*c+1)
    q = u*(9*u+1)
    V = q/10
    U = V*(40*V+1)
    k = U*(45*U+2)
    F = (36*k*k+5*k+1)/7
    return (2*c,6*c*c,2*u,q,6*U,2*k,2*F), (u,q,V,U,k,F)


def polynomials(W,a,d,B):
    """Check every gap and reduced-denominator identity coefficientwise."""
    labels = []
    for i,(m,r,g) in enumerate(W):
        n = W[(i+1)%len(W)][0]
        assert gcd(m,r)==gcd(g,d)==1 and 0<r<d*m and r==g*n
        N = ((B+r)/m).integer()
        ((N-a)/d).integer()
        assert gcd(int(B.c[0]),m*d)==1
        assert all(mod(z,m*d)==0 for z in B.c[1:])
        labels.append(N)
        B = (B*N/g).integer()
        assert B*r == (N*m-r)*N*n
    labels.append((B+W[0][1])/W[0][0])
    for i,(m,r,g) in enumerate(W):
        h,k,_ = W[(i+1)%len(W)]
        s = Q(r,m)
        assert (labels[i+1]-Q(k,h))*s == labels[i]*(labels[i]-s)
    return labels,B


def certificate():
    gaps = [Q(r,m) for m,r,g in PZ]
    assert gaps == [2,Q(3,2),Q(4,3),Q(5,4),Q(6,5),Q(7,6)]
    qs,_ = pau(X)
    for i,(m,r,g) in enumerate(PZ):
        n = r//g
        assert (3*n*qs[i+1]-1)*r == (3*m*qs[i]-1)*(3*qs[i]+1)*n
    for C,H,R,K in [(20,70,293,350),(293,350,20,70),
                    (55,70,118,350),(118,350,55,70)]:
        c = C+H*X
        qs,aux = pau(c)
        for f in aux:
            f.integer()
        F = aux[-1]
        ((F-R)/K).integer()
        labels,B = polynomials(PZ,1,6,6*c-1)
        assert labels == [3*q+1 for q in qs] and B==6*F-1
        assert len(F.c)==65 and all((q/2).integer() for q in qs)
        for i,(m,r,g) in enumerate(PZ):
            assert qs[i+1].c[0]>qs[i].c[0]
    labels,B = polynomials(G7,5,7,9620+23310*X)
    assert len(((B-9620)/23310).integer().c)==129
    assert labels[-1]==B+3
    print("Polynomial identities: four degree-64 switches and degree-128 G7")


def replay(W,a,d,b,turns=2):
    """Direct least eligible unused choices; no recurrence-only simulation."""
    assert gcd(b,d*W[0][0])==1 and b>d*W[0][0]
    start = b
    last = 0
    x = Q(W[0][0],b)
    bits = []
    for j in range(turns):
        if W==PZ:
            c = (b+1)//6
            assert b==6*c-1 and c%7==6 and (c%5==0 or c%25==18)
            qs,aux = pau(Q(c))
            assert all(q.denominator==1 and q%2==0 for q in qs)
            assert aux[1]%25 == (0 if c%5==0 else 10)
            assert aux[4]%7==1
            t = (aux[4]-1)/7
            assert aux[-1]==7*(36*t*t+11*t)+6
        else:
            assert b%23310==9620
        for i,(m,r,g) in enumerate(W):
            assert (x.numerator,x.denominator)==(m,b)
            lower = max(last+1,(b+m-1)//m)
            N = lower+(a-lower)%d
            assert N>last and (N-d)*m<b<N*m and N*m-b==r
            assert gcd(r,b*N)==gcd(r,b*b)==g
            if W==PZ:
                assert b==3*m*qs[i]-1 and N==3*qs[i]+1
                if start==119 and j==i==0:
                    assert N==121
            x -= Q(1,N)
            last = N
            b = b*N//g
            assert x>0 and x.numerator==r//g and x.denominator==b
            assert b>N*(r//g) and gcd(b,d)==1
        if W==PZ:
            assert b==6*aux[-1]-1
            assert aux[-1]%7==6 and (aux[-1]%25==18 if c%5==0 else aux[-1]%5==0)
        else:
            assert b%23310==9620
        bits.append(b.bit_length())
    print("A", (a,d), "start",start,"return bits",bits)


def ball(W,a,d,p,z,h,target):
    """Gauss depth recursion, not a surjectivity assumption."""
    ledger = []
    for m,r,g in W:
        l = v(m*d,p)
        e = v(m*g,p)
        assert h>=l and (z+r-a*m)%p**l==0 and (not l or z%p)
        assert z*(z+r)%p**e==0
        gain = min(h,v(2*z+r,p))
        ledger.append((z,h,gain,e))
        h += gain-e
        assert h>=1
        z = mod(Q(z*(z+r),m*g),p**h)
    R,K = target
    assert h>=K and (z-R)%p**K==0
    return ledger,(z,h)


def newton_depth(P,p):
    # Fixed divisor of P(T)-P(0) from the nonconstant Newton coefficients.
    vals = []
    for k in range(len(P.c)):
        y = Q(0)
        for a in reversed(P.c):
            y = y*k+a
        vals.append(y)
    orders = []
    while len(vals)>1:
        vals = [b-a for a,b in zip(vals,vals[1:])]
        if vals[0]:
            orders.append(v(vals[0].numerator,p)-v(vals[0].denominator,p))
    return min(orders)


def budgets():
    assert newton_depth(pau(X)[1][2],2)==0
    assert newton_depth(pau(5*X)[1][-1],5)==2
    assert newton_depth(pau(18+25*X)[1][-1],5)==1
    assert newton_depth(pau(6+7*X)[1][-1],7)==1
    for c,t in [(20,293),(293,20),(55,118),(118,55)]:
        for p,h,k in [(2,2,2),(3,1,1),(5,1 if c%5==0 else 2,1 if t%5==0 else 2),(7,1,1)]:
            L,out = ball(PZ,1,6,p,(6*c-1)%p**h,h,(6*t-1,k))
            assert out[1]-h=={2:1,3:0,5:k-h,7:0}[p]
            depths = {2:[2,4,3,4,2,4,3],3:[1,2,2,1,2,2,1],
                      5:[1,2,2,2,2,1,2] if h==1 else [2,2,2,2,2,1,1],
                      7:[1]*7}
            assert [row[1] for row in L]+[out[1]]==depths[p]
            assert sum(e for z,H,w,e in L)=={2:4,3:2,5:1,7:1}[p]
    for p,h in [(2,1),(3,2),(5,1),(7,1),(37,1)]:
        L,out = ball(G7,5,7,p,9620%p**h,h,(9620,h))
        assert out[1]-h==(2 if p==3 else 0)
        if p==3:
            assert L==[(8,2,0,0),(7,2,0,1),(2,1,1,0),(4,2,2,0),
                       (20,4,0,0),(17,4,0,1),(1,3,1,0)] and out==(53,4)
        if p==7:
            assert L==[(2,1,1,0),(10,2,0,0),(10,2,0,0),(11,2,0,0),
                       (34,2,0,0),(43,2,0,0),(47,2,0,1)] and out==(2,1)
        if p in (3,7):
            print("G7",p,L,out)
    Y = 2+7*X
    for m,r,g in G7:
        Y = Y*(Y+r)/(m*g)
    assert ((Y-2)/7).red(7)==Poly([5,4,4])
    for p,i in [(3,3),(5,1),(7,0),(37,6)]:
        z = Q(-G7[i][1],2)
        for m,r,g in G7[i:]:
            assert z.denominator%p and (m*7%p or z.numerator%p)
            assert mod(z+r-5*m,p**v(7*m,p))==0
            z = z*(z+r)/(m*g)
        assert mod(z-9620,9 if p==3 else p)==0
    assert 23310==2*9*5*7*37 and 9620%370==0
    # Polynomial reductions, including critical inputs.
    assert pau(Q(0))[1][-1]==Q(1,7)
    assert ((pau(5*X)[1][-1]-18)/25).red(5)==Poly([0,0,3,0,3])
    assert (pau(18+25*X)[1][-1]/5).red(5)==Poly([1,3])
    k,F = pau(6+7*X)[1][-2:]
    assert ((k-1)/7).red(7)==Poly([4,1])
    assert ((F-6)/7).red(7)==Poly([4,5,1])
    for c in range(1,1226):
        if c%7==6 and (c%5==0 or c%25==18):
            qs,(u,q,V,U,k,F) = pau(Q(c))
            assert F%2==1-c%2 and F%3==int(c%3==0)
            assert F%7==6 and q%2==0
            for p in (2,3,5,7):
                w = [v(int(6*m*z-2+r),p) for (m,r,g),z in zip(PZ,qs)]
                e = sum(v(m*g,p) for m,r,g in PZ)
                gain = sum(w)-e
                assert gain=={2:1+v(c,2)+v(int(45*U+1),2),
                              3:v(c,3)+v(int(80*V+1),3),
                              5:v(c,5) if c%5==0 else -1,
                              7:v(int(72*k+5),7)-1}[p]
                if p==5:
                    assert w==([v(c,5),0,0,0,0,1] if c%5==0 else [0]*6)
    print("Pauzner Gauss and pointwise budgets passed")


def critical(W,p,H):
    result = []
    for i,(_,r,_) in enumerate(W):
        z = Q(-r,2)
        for j in range(H+1):
            m,r,g = W[(i+j)%len(W)]
            if z.denominator%p==0 or (m%p==0 and z.numerator%p==0):
                result.append(j)
                break
            z = z*(z+r)/(m*g)
        else:
            result.append(None)
    return result


def odd_and_critical():
    assert critical(PZ,5,12)==[None,None,3,1,1,None]
    assert critical(PZ,7,12)==[6,5,4,3,2,None]
    assert critical(PZ,3,12)==[None,1,1,None,1,1]
    for p,i,h,res in [(5,0,2,7),(5,1,2,14),(5,5,2,7),(7,5,2,14),
                      (3,0,1,2),(3,3,1,2)]:
        z = Q(-PZ[i][1],2)
        for m,r,g in PZ[i:]:
            assert z.denominator%p and (m%p or z.numerator%p)
            assert mod(z+r-m,p**v(m,p))==0
            z = z*(z+r)/(m*g)
        assert mod(z,p**h)==res
    assert critical(LOW,13,4)==[4,3,1,1,4,3,1,1]
    for p,roots in [(13,[6,7]),(43,[13,30])]:
        assert critical(ODD,p,2)==[1,1]
        assert [u for u in range(p) if (u*u+3)%p==0]==roots
        for r in roots:
            images = set()
            for k in range(p):
                u = r+k*p
                b = 26*u-43
                y = b*u
                assert (2*b+43)*(2*y+78)%p
                n = Q(y+78,43)
                up = Q(43,78)*(n*n+3)-n
                assert up*26-43 == Q(y*(y+78),129)
                images.add(mod(up,p))
            assert images==set(range(p))
    for b in range(1,4*9*9,2):
        y = Q(b*(b+43),26)
        T = y*(y+78)/129
        if b%4==3:
            assert mod(y,2)==1 and mod(T,4)==3
            assert mod(2*b+43,2)==1 and mod(2*y+78,4)==0
        assert (mod(y,3)==0)==(b%3 in (0,2))
        if b%3==0:
            z = b//3
            assert mod(T/3,3)==z*(z+1)%3
            if b%9==0:
                assert mod(T/b,3)==1 and mod((2*y+78)/3,3)
    print("Critical exit times, odd branches and lifts passed")

def short_words(a,d):
    """One d-block starting at head one, necessary filters only."""
    def extend(b,m,W):
        if len(W)==d:
            if m==1 and b==b0:
                yield W
            return
        for r in range(1,d*m):
            if (m*a-b-r)%d or gcd(m,r)>1:
                continue
            for g in range(1,r+1):
                if r%g or gcd(d,g)>1:
                    continue
                row = (m,r,g)
                if W:
                    h,s,f = W[-1]
                    if not any((h*z*z+f*r-2*a*s)%s==0 for z in range(s)):
                        continue
                yield from extend(b*a*pow(g,-1,d)%d,r//g,W+(row,))
    for b0 in range(1,d):
        if gcd(b0,d)==1:
            yield from extend(b0,1,())


def no_two(W,a,d,p):
    h = 1+v(d,p)+2*sum(v(m*g,p) for m,r,g in W)
    for start in range(p**h):
        z,t = start,h
        for m,r,g in W*2:
            l = v(m*d,p)
            e = v(m*g,p)
            assert t>=l and t>e
            if (l and z%p==0) or (z+r-a*m)%p**l or z*(z+r)%p**e:
                break
            t -= e
            z = mod(Q(z*(z+r),m*g),p**t)
        else:
            return False
    return True


def short():
    for a,d in [(1,3),(2,3),(1,4),(3,4)]:
        words = list(short_words(a,d))
        C2 = {w for w in words if no_two(w,a,d,2)}
        C3 = {w for w in words if no_two(w,a,d,3)}
        counts = len(words),len(C2),len(C3),len(C2|C3)
        assert counts=={(1,3):(3,3,2,3),(2,3):(0,0,0,0),
                        (1,4):(32,31,12,32),(3,4):(32,31,12,32)}[a,d]
        print("head-one filter",a,d,counts)


def main():
    certificate()
    budgets()
    odd_and_critical()
    short()
    for a,d in [(1,3),(1,6)]:
        for b in [119,6*118-1]:
            replay(PZ,a,d,b)
    for b in (9620,9620+23310):
        replay(G7,5,7,b)
    print("[EXACT COMPUTATION] PASS")


if __name__=="__main__":
    main()

