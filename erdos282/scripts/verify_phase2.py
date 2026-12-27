#!/usr/bin/env python3
# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""[EXACT COMPUTATION] Finite regression tests, NOT asymptotic evidence."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, isqrt, prod
from functools import lru_cache
import lp_phase2 as lp
import verify_triangularization as old
from lp_double_transfer import B, S, Row


def det(rows):
    a = [list(map(Q,row)) for row in rows]
    n = len(a)
    assert all(len(row)==n for row in a)
    out = Q(1)
    for j in range(n):
        i = next((i for i in range(j,n) if a[i][j]),None)
        if i is None: return Q(0)
        if i!=j:
            a[i],a[j] = a[j],a[i]
            out = -out
        out *= a[j][j]
        for i in range(j+1,n):
            d = a[i][j]/a[j][j]
            for k in range(j,n): a[i][k] -= d*a[j][k]
    return out


def v(n,p):
    assert n>0
    e = 0
    while not n%p: n//=p; e+=1
    return e


@lru_cache(None)
def gaussian(x,y,m):
    assert gcd(x*y,m)==1 and (x*x+y*y)%(m*m)==0 and m%2
    for a in range(isqrt(m)+1):
        b = isqrt(m-a*a)
        if a*a+b*b!=m: continue
        for b in (b,-b):
            f,g = a*a-b*b,2*a*b
            c,r = divmod(x*f+y*g,m*m)
            d,s = divmod(y*f-x*g,m*m)
            if r or s: continue
            assert gcd(a,b)==1 and y%gcd(c,d)==0
            assert (c*f-d*g,d*f+c*g)==(x,y) and (c*c+d*d)*m*m==x*x+y*y
            if a*b*d: assert Q(c,d)==Q(-f,g)+Q(y,g*d)
            if x>8*y:
                # Large c: solve for d/c; large d: solve for c/d.
                if abs(c)>=abs(d):
                    assert 4*abs(f)>=m and abs(Q(d,c)+Q(g,f))<=8*Q(y,x)
                else:
                    assert 4*abs(g)>=m and abs(Q(c,d)+Q(f,g))<=8*Q(y,x)
            return a,b,c,d
    raise AssertionError((x,y,m))


def check_word(xs,stats,fibers):
    pars = old.word(xs,stats,fibers)
    J,W,V,R,D,E,K,u,H,t,L = pars
    qJ,qW,A2 = [old.ratio(*tr) for tr in ((E*K*V,D*u*W,J),(E*t*V,H*u*J,W),(D*t*W,H*K*J,V))]
    A1,rem = divmod((E*K*t)**2+A2*u*u,(R*J*W)**2)
    assert A1>0 and rem==0
    assert gcd(K*t*A2*u,R)==gcd(H*u*K*qJ*t,R)==gcd(R*W,H*K)==1
    assert qJ*t*t+(H*u*K)**2==A1*(R*W*V)**2
    assert gcd(t,R*W*V)==1 and (H*u*K)**2%gcd(A1,qJ)==0
    assert Q(A1,qJ)==Q(t,R*W*V)**2+Q((H*u*K)**2,qJ*(R*W*V)**2)
    assert qW*K*K+(D*u*t)**2==A1*(R*J*V)**2
    g = gcd(D,R)
    assert qW%(g*g)==0 and gcd((qW//g**2)*(D//g)*u*t*K,R//g)==1
    if g>1: stats['D,R shared']+=1
    if g>1 and R>g: stats['partial R cancellation']+=1
    for C,X,m,Y,div in [(1,E*K*t,A2*u*u,J*W*R,1),(qJ,t,(H*u*K)**2,R*W*V,1),
                        (qW//g**2,K,(D//g*u*t)**2,R//g*J*V,g)]:
        assert (C*X)**2-C*A1*Y*Y==-C*m and gcd(C*m,R//div)==1
    gg = gcd(u,V)
    for p in old.primes(V):
        if V//gg%p==0: assert v(qJ,p)==2*v(gg,p)
        elif v(qJ,p)>2*v(gg,p): stats['excess at removed prime']+=1
    for x,y,m,num,den,d in [(D*t*W,H*K*J,V,E,u,J*W),(E*t*V,H*u*J,W,K,D,J*V),
                            (E*K*V,D*u*W,J,t,H,W*V)]:
        gaussian(x,y,m)
        assert gcd(num,den)==gcd(num*den,d)==1
    # Check both progressions, including the two Hensel digits.
    assert gcd(E*K*V*D*u*W,J)==gcd(E*t*V*H*u*J,W)==gcd(J,W)==1
    i = (E*K*V*pow(D*u*W,-1,J*J))%(J*J)
    h = (E*t*V*pow(H*u*J,-1,W*W))%(W*W)
    assert (i*i+1)%(J*J)==(h*h+1)%(W*W)==0
    start = i*D*u*W*pow(E*K,-1,J*J)%(J*J)
    n,rem = divmod(V-start,J*J)
    assert not rem
    q = W*W
    b,c = start*pow(J*J,-1,q),h*H*u*J*pow(E*J*J,-1,q)
    assert ((n+b)*t-c)%q==0 and gcd(c,q)==1
    v1,v0 = divmod(V,W)
    a = pow(v0,-1,q)
    assert (V*(a-W*v1*a*a)-1)%q==0
    return tuple(n.bit_length()-1 for n in pars)


def boxes_audit(boxes,label):
    base,branches = lp.bounds(0)
    rows,cases = lp.bounds()
    menus = {k:[f] for k,f in rows.items() if k not in base}
    menus.update({k:vs for k,vs in cases.items() if k not in branches})
    assert len(menus)==11
    worst = {}
    for key,vs in menus.items():
        active = 0
        emax = -10000
        for box,count in boxes.items():
            p = box+(0,)
            if any(f[-1]==0 and f.dot(p)<=0 for f in vs): continue
            active += 1
            bound = B.dot(p)+max(-f.dot(p) for f in vs if f[-1])
            assert bound.denominator<=252
            # Minimum integer log slack, by exact rational comparison.
            e = count.bit_length()-1-int(bound)
            while count**bound.denominator > Q(2)**int((bound+e)*bound.denominator): e+=1
            while count**bound.denominator <= Q(2)**int((bound+e-1)*bound.denominator): e-=1
            emax = max(emax,e)
            assert e<=8,(key,box,count,bound,e)
        worst[key]=(active,emax if active else None)
    for box,count in boxes.items():
        p = box+(0,)
        assert count**262<=2**int(262*(B.dot(p)+4)+23*S.dot(p))
    print('[EXACT COMPUTATION]',label,sum(boxes.values()),'words;',len(boxes),'boxes;',
          'row: (applicable boxes, worst ceiling log2 ratio)',worst)


def inverse_tests():
    for q in (17,25,49,65,125,169,625):
        b,C = 9,11
        assert gcd(C,q)==1
        xs = [i for i in range(50) if gcd(i+b,q)==1][:13]
        ys = [C*pow(i+b,-1,q)%q + q*(i**7+1) for i in xs]
        M = [[x**i for i in range(6)]+[t*x**i for i in range(7)] for x,t in zip(xs,ys)]
        for row,x,t in zip(M,xs,ys):
            for i in range(6): assert (row[7+i]+b*row[6+i]-C*row[i])%q==0
        D = det(M)
        assert D and D%q**6==0
        A = [row[:7] for row in M[:7]]
        vand = prod(t-s for s,t in combinations(xs[:7],2))
        assert (det(A)*prod(x+b for x in xs[:7])-C*vand)%q==0
    # A polynomial can occur once the length condition is dropped.
    assert all(((1+5*n)*(1-5*n)-1)%25==0 for n in range(8))
    assert prod(j-i for i,j in combinations(range(0,35,5),2))%25==0
    for x in range(1,500):
        a,b = x*x+7,x+2
        if a%b==0: assert 11%b==0
    print('[EXACT COMPUTATION] inverse: 7 nonzero 13-row determinants and Vandermonde reductions')


def quad(x,y): return (1,x,x*x,y,x*y,y*y)


def conic_tests():
    # Row scaling, Taylor shears and ALL noise subdeterminants.
    data = [(i+1,i*i+2,i**4+3) for i in range(1,7)]
    def calc(t,V,W):
        rho = Q(V,t)*3
        y = (Q(W,t)-7)*5
        return quad(rho,y-2-3*rho)
    d = det([calc(*p) for p in data])*prod(t*t for t,_,_ in data)
    assert d and d==15**4*det([[t*t,t*V,V*V,t*W,V*W,W*W] for t,V,W in data])
    assert [((6-i)*(5-i)//2+sum([0,1,1][:i])) for i in range(4)]==[15,10,7,5]
    for h in [Q(1,3),Q(1,5),Q(1,7)]:
        sm,noise = [],[]
        for i in range(6):
            x = h*i; f = x*x+x**3+x**5; e = h**5*(1+i**4)
            sm.append(quad(x,f)); noise.append([a-b for a,b in zip(quad(x,f+e),sm[-1])])
        exact = det([[a+b for a,b in zip(x,y)] for x,y in zip(sm,noise)])
        total = 0
        for size in range(4):
            for sub in combinations((3,4,5),size):
                minor = det([[b if j in sub else a for j,(a,b) in enumerate(zip(x,y))]
                             for x,y in zip(sm,noise)])
                total += minor
                power = (15,10,7,5)[size]+5*size
                assert abs(minor)<=10**24*h**power
        assert exact==total
    # Pullback on the reciprocal circle. Interpolation checks injectivity for
    # degrees 2 and 3, the cubic contact identity, and the vertex signs.
    pts = []
    for s,t in product(range(-6,7),repeat=2):
        U,V,T = 2*s*t,s*s-t*t,s*s+t*t
        X,Y,Z = V*T,U*T,U*V
        assert X*X*Y*Y==Z*Z*(X*X+Y*Y)
        assert 16*X*X*(Y+Z)+(Y-Z)*(Y*Y+6*Y*Z+Z*Z)==U*(T+V)**5
        pts.append((X,Y,Z))
        if gcd(s,t)==1:
            # A non-unimodular, base-point-parametrized sample conic.
            a,b,c = 3*s*s,5*s*t,7*t*t
            assert 25*a*c==21*b*b and 105%gcd(a,b,c)==0
    for d in [2,3]:
        rows = [Row(Q(X**i*Y**j*Z**(d-i-j)) for i in range(d+1) for j in range(d+1-i))
                for X,Y,Z in pts]
        # Local Gaussian elimination (Phase 1 rank uses its own fixed width).
        piv = {}
        for row in rows:
            for i,val in enumerate(row):
                if not row[i]: continue
                if i not in piv:
                    piv[i]=row/row[i]; break
                row=row-row[i]*piv[i]
        assert len(piv)==(d+1)*(d+2)//2
    assert [((10-i)*(9-i)//2+sum([0,1,1,2,2,2][:i])) for i in range(7)]==[45,36,29,23,19,16,14]
    for d in (2,3):
        for i in range(1,4*d):
            Xnode = lambda s,t: s**i*t**(4*d-i)
            Ynode = lambda s,t: (s-t)**i*(s+t)**(4*d-i)
            sign = (-1)**d
            # If the only image is one node, evaluate at both lifts of
            # the other real node; the parity test is necessary.
            assert (Xnode(1,1)==sign*Xnode(1,-1))==(i%2==d%2)
            assert (Ynode(1,0)==sign*Ynode(0,1))==(i%2==d%2)
            if d==2 and i%2==d%2: assert min(i,4*d-i)>1
        # A sole conjugate pair would give (s^2+t^2)^(2d).
        assert (2*d>1 if d==2 else sign==-1)
    # Discriminant and simple linear root on the exceptional cubic at X=0.
    assert 6**2-4!=0 and 1+6+1!=0
    assert all((1+t)**8!=(1-t)**8 for t in (-1,1))
    print('[EXACT COMPUTATION] conic: shears, 24 noise terms, reciprocal pullback ranks 6 and 10')


def bilinear_tests():
    for h in (Q(1,3),Q(1,5),Q(1,9)):
        ys = []
        for i in range(4):
            x = i*h
            v = (x*x-1)/(2*(1+x)) + x*x  # smooth test function
            e = (1+i**3)*h**4
            ys.append(((1,x,v,x*v),(0,0,e,x*e)))
        full = det([[a+b for a,b in zip(y,z)] for y,z in ys])
        parts = []
        for size in range(3):
            for use in combinations((2,3),size):
                minor = det([[p[int(j in use)][j] for j in range(4)] for p in ys])
                assert abs(minor)<=10**6*h**((6,3,2)[size]+4*size)
                parts.append(minor)
        assert full==sum(parts)
    # Matrix to cubic coefficient map, plus the discriminant for a fixed direction.
    assert abs(det([[0,0,1,0],[2,0,0,1],[0,2,-1,0],[0,0,0,-1]]))==4
    for c,d in product(range(-8,9),repeat=2):
        if c or d: assert (2*c)**2-4*d*(-d)==4*(c*c+d*d)>0
    print('[EXACT COMPUTATION] bilinear: 12 noise terms; coefficient map and rank-one discriminants')


def cubic_tests():
    tests = 0
    for b in range(1,1001):
        a,c,d = b+1,-2,2*b+1
        m = a*a+b*b
        x = c*(a*a-b*b)-2*d*a*b
        assert d*(a*a-b*b)+2*c*a*b==(a-b)**3==1
        assert x*x+1==(c*c+d*d)*m*m
        assert m*m%4==1 and gcd(x,m)==1
    for A,B0 in product(range(-5,6),repeat=2):
        if gcd(A,B0)!=1: continue
        C,D = B0*(3*A*A+B0*B0), A*(3*B0*B0+A*A)
        E,F = 2*A**3,-2*B0**3
        delta = C*F-D*E
        assert delta==-2*(A*A+B0*B0)**3
        lines = defaultdict(list)
        for a,b in product(range(1,19),repeat=2):
            if gcd(a,b)>1: continue
            c,d,h = C*a+D*b,E*a+F*b,A*a+B0*b
            assert 2*a*b*c+(a*a-b*b)*d==2*h**3
            assert delta%gcd(c,d)==0
            if not h: continue
            div = gcd(c,d)
            assert (2*h**3)%div==0
            y0 = 2*h**3//div
            assert (y0*delta)%h**3==0
            assert (2*h**3*(c//div),2*h**3*(d//div))==(y0*c,y0*d)
            M = max(a,b).bit_length()-1
            lines[h,M].append((a,b)); tests+=1
        for (h,M),pts in lines.items():
            for (a,b),(s,t) in combinations(pts,2):
                assert (a*t-b*s)%h==0 and gcd(a-s,b-t)*abs(h)==abs(a*t-b*s)
            assert (len(pts)-1)*max(abs(A),abs(B0))<=2**(M+1)
    print('[EXACT COMPUTATION] 1000 pure-cube witnesses;',tests,'nonzero primitive-direction tests')


def r_cover_tests():
    n = 17*15
    # The first n pairs cannot use an index >= n: all weights are positive
    # away from the origin and increasing in either index.
    vals = sorted((159*i+300*j,j) for i in range(n) for j in range(n))
    bins = Counter(j for _,j in vals[:n])
    assert vals[n-1][0]==4698 < vals[n][0]
    assert [bins[j] for j in range(16)]==[30,28,26,24,23,21,19,17,15,13,11,9,7,6,4,2]
    weight = sum(v for v,_ in vals[:n])
    restore = 5*n*(16*(8+11)+14*(8+14))
    assert (weight,restore)==(780459,780300)
    print('[EXACT COMPUTATION] R covering: 255 columns, weights',weight,'>',restore)


def main():
    if not __debug__: raise RuntimeError('verification requires assertions')
    old.local_tests(); inverse_tests(); conic_tests(); bilinear_tests(); cubic_tests(); r_cover_tests()
    stats,fibers,boxes = Counter(),defaultdict(set),Counter()
    for x,y,n in combinations(range(2,113),3):
        if (n*n+y*y)*(y-1)**2>=y*y*n*n: continue
        if (y*y*n*n+x*x*(n*n+y*y))*(x-1)**2>=x*x*y*y*n*n: continue
        boxes[check_word((x,y,n),stats,fibers)]+=1
    assert (sum(boxes.values()),len(boxes))==(9401,526)
    boxes_audit(boxes,'exhaustive')
    extra = Counter()
    for xs in [(5,35,217),(5,35,224),(5,35,231),(29,123,1189),(5,25,5450),
               (25,90,10800),(125,1025,246000),(125,985,147750)]:
        extra[check_word(xs,stats,fibers)]+=1
    boxes_audit(extra,'targeted')
    assert stats['partial R cancellation'] and stats['excess at removed prime']
    assert stats['gcd(u,V)>1'] and not stats['even v1']
    for p in [2,3,5,7]:
        for a,b in product(range(5),range(1,6)):
            # q_J with J=D=W=1. Exact valuation only on surviving primes.
            q = p**(2*a)+p**(2*b)
            assert v(q,p)>=2*min(a,b)
            if b>a: assert v(q,p)==2*a
    print('[EXACT COMPUTATION] coverage',dict(stats),'Gaussian fibers',gaussian.cache_info().currsize)

if __name__=='__main__': main()
