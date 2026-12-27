#!/usr/bin/env python3
"""[EXACT COMPUTATION] Exhaustive finite audit of the algebra and dyadic envelopes."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import gcd, lcm, isqrt
from itertools import combinations
import lp_double_transfer as lp


def primes(n):
    p = 2
    while p*p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def minimal(q, multiple):
    assert multiple**2 % q.denominator == 0
    m = multiple
    for p in primes(multiple):
        while m % p == 0 and (m//p)**2 % q.denominator == 0:
            m //= p
    a = q*m*m
    assert a.denominator == 1
    assert all(a.numerator % (p*p) for p in primes(m))
    return a.numerator, m


def step(A, M, B, N, x):
    f = gcd(M, N)
    u, v = M//f, N//f
    assert lcm(M,N) == lcm(x,M) == lcm(x,N)
    d, rem = divmod(x, u*v)
    assert rem == 0 and f % d == 0
    e = f//d
    assert gcd(u,v) == gcd(e,u*v) == gcd(B,v) == 1
    assert A*v*v == e*e+B*u*u
    return d,e,u,v


def ratio(x,y,m):
    assert gcd(x*y,m) == 1 and (x*x+y*y) % (m*m) == 0
    assert m % 2 == 1
    return (x*x+y*y)//(m*m)


def word(xs, stats, fibers):
    x1, x2, N = xs
    q3 = F(1,N*N)
    q2 = q3+F(1,x2*x2)
    q1 = q2+F(1,x1*x1)
    assert all(F(1,x*x) <= q < F(1,(x-1)**2) for x,q in zip(xs,(q1,q2,q3)))
    assert x1**3 <= 6*x2*x2 and x2**3 <= 6*N*N
    A1,M1 = minimal(q1,lcm(*xs))
    A2,M2 = minimal(q2,lcm(x2,N))
    d1,e1,u,v1 = step(A1,M1,A2,M2,x1)
    d2,e2,u2,V = step(A2,M2,1,N,x2)
    assert v1*V*M1 == N*u*u2 and v1%2==V%2==1
    assert e1**2 <= A1*v1**2 <= 4*e1**2 and e2**2 <= A2*V**2 <= 4*e2**2
    J = gcd(v1,u2)
    R,H = gcd(v1//J,d2),gcd(u2//J,d1)
    W,K = v1//(J*R),u2//(J*H)
    L = gcd(d1//H,d2//R)
    D,E = d1//(H*L),d2//(R*L)
    g = gcd(d1*v1,d2*u2)
    assert g == J*R*H*L and gcd(D*W,E*K) == 1
    t = gcd(e1,e2)
    assert (e1,e2) == (E*K*t,D*W*t) and M1 == H*L*D*E*K*t*u
    assert all(gcd(a,b)==1 for a,b in [(J,W),(J,V),(W,V),(E,u),(K,D),(t,H)])
    assert A1*(R*J*W*V)**2 == (E*K*t*V)**2+(D*u*t*W)**2+(H*u*K*J)**2
    assert E*K*V > D*u*W and E*t*V > H*u*J and D*t*W > H*K*J
    qJ = ratio(E*K*V,D*u*W,J)
    qW = ratio(E*t*V,H*u*J,W)
    qV = ratio(D*t*W,H*K*J,V)
    assert qV == A2
    assert u % gcd(E*K*V,D*u*W) == 0 and H*u % gcd(E*t*V,H*u*J) == 0
    assert gcd(D*t*W,H*K*J) == 1
    C = A1*R*R
    assert qJ*qW == C*E*E*V**4+(D*H*u*u)**2
    assert qJ*qV == C*D*D*W**4+(E*H*K*K)**2
    assert qW*qV == C*H*H*J**4+(E*D*t*t)**2
    for m,X,Z,q in [(J,H*u*K,t,qJ),(W,D*u*t,K,qW),(V,E*K*t,u,qV)]:
        assert C*(J*W*V//m)**2-X*X == Z*Z*q
    for m,n,s,p,b,c in [(J,W,V,H*u*K,D*u*t,E*K*t),(J,V,W,H*u*K,E*K*t,D*u*t),
                        (W,V,J,D*u*t,E*K*t,H*u*K)]:
        B=C*s*s
        assert (B*m*m-b*b)*(B*n*n-p*p) == b*b*p*p+B*(c*s)**2
        assert B*m*m>b*b and B*n*n>p*p
    gg = gcd(u,V)
    assert qJ % gg**2 == 0
    mod = (V//gg)**2
    assert gcd(qJ//gg**2,mod)==1
    assert (qJ//gg**2*J**2-(D*(u//gg)*W)**2) % mod == 0
    assert C*J**2*W**2*V**2-(E*K*t*V)**2-(D*u*t*W)**2 == (H*u*K*J)**2
    for m,X,Y in [(J,E*K*V,D*u*W),(W,E*t*V,H*u*J),(V,D*t*W,H*K*J)]:
        # Primitive slopes in the same root class have determinant divisible by m^2.
        d = gcd(X,Y)
        p,q = X//d,Y//d
        root = p*pow(q,-1,m*m) % (m*m)
        key = m,root,p.bit_length(),q.bit_length()
        fibers[key].add((p,q))
    for key,flag in [('J>1',J>1),('shared v',gcd(v1,V)>1),('even v1',v1%2==0),
                     ('square A1',isqrt(A1)**2==A1),('gcd(u,V)>1',gg>1),
                     ('partial numerator gcd',gcd(A1,M1)>1 or gcd(A2,M2)>1)]:
        stats[key] += int(flag)
    return (J,W,V,R,D,E,K,u,H,t,L)


def audit_boxes(boxes):
    rows,cases=lp.bounds()
    worst=F(0)
    # Work with lower endpoints. A slack of C on a log row means a factor
    # 2^C. Test the exact finite ratios, NOT an asymptotic implied constant.
    numeric = [v for v in rows.values() if v[-1]==1]
    for box,count in boxes.items():
        p=box+(0,)
        assert all(v.dot(p)<=30 for v in rows.values() if v[-1]==0)
        limits=[-v.dot(p) for v in numeric]
        for vs in cases.values():
            if any(not v[-1] and v.dot(p)<=0 for v in vs):
                continue
            limits.append(max(-v.dot(p) for v in vs if v[-1]))
        budget=lp.B.dot(p)+min(limits)
        assert (6*budget).denominator==1
        factor=F(count**6)/F(2)**int(6*budget)
        worst=max(worst,factor)
        assert count**11 <= 2**int(11*lp.B.dot(p)+lp.S.dot(p))*2**44
    assert worst<=1
    print('[EXACT COMPUTATION] boxes:',len(boxes),'max (count/min raw envelope)^6:',worst)


def local_tests():
    tests=0
    for p in primes(2*3*5*7*11*13*17*19):
        q=p
        while q<=4096:
            hist=Counter(a*a%q for a in range(q) if a%p)
            assert max(hist.values()) <= (4 if p==2 else 2)
            assert p!=2 or q<4 or q-1 not in hist
            tests+=1
            q*=p
    # Exact square/nonsquare norm sanity test; count by prescribed norm
    # and dyadic pair. At most one generator per ideal in a factor-two box.
    fibers=Counter()
    for a in range(1,51):
        for y in range(1,45):
            for x in range(1,60):
                n=a*y*y-x*x
                if n>0:
                    fibers[a,n,x.bit_length(),y.bit_length()]+=1
    for (_,n,_,_),size in fibers.items():
        if size>1:
            tau=sum(2-(d*d==n) for d in range(1,isqrt(n)+1) if n%d==0)
            assert size<=tau*tau
    print('[EXACT COMPUTATION] prime powers:',tests,'Pell boxes:',len(fibers))


def main():
    if not __debug__:
        raise RuntimeError('verification requires assertions')
    local_tests()
    stats,boxes,fibers=Counter(),Counter(),defaultdict(set)
    top=112
    seen=0
    for x,y,n in combinations(range(2,top+1),3):
        # Tail comparisons by cross multiplication; both upper endpoints strict.
        if (n*n+y*y)*(y-1)**2>=y*y*n*n: continue
        if (y*y*n*n+x*x*(n*n+y*y))*(x-1)**2>=x*x*y*y*n*n: continue
        pars=word((x,y,n),stats,fibers)
        boxes[tuple(a.bit_length()-1 for a in pars)]+=1
        seen+=1
    print('[EXACT COMPUTATION] increasing greedy triples through',top,':',seen)
    audit_boxes(boxes)
    for xs in [(5,35,217),(5,35,224),(5,35,231),(29,123,1189),(5,25,5450)]:
        word(xs,stats,fibers)
    for (m,_,i,j),points in fibers.items():
        ordered=sorted(points,key=lambda pq:F(*pq))
        assert len(points) <= 1+(2**(i+j))//(m*m)
        for (p,q),(a,b) in zip(ordered,ordered[1:]):
            assert a*q>p*b and (a*q-p*b)%(m*m)==0
    print('[EXACT COMPUTATION] incl. five additional tests:',dict(stats))
    print('[EXACT COMPUTATION] slope classes:',len(fibers))


if __name__=='__main__':
    main()
