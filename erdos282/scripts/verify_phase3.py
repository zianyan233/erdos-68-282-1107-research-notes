#!/usr/bin/env python3
# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""[EXACT COMPUTATION] Deterministic finite regressions, not asymptotic proofs."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, prod, comb
from functools import lru_cache
import lp_phase3 as lp
import verify_phase2 as prev
from verify_phase2 import det
from verify_triangularization import word, primes


def cross(v,w):
    return v[0]*w[1]-v[1]*w[0]


@lru_cache(None)
def reduce_lattice(m,c,X,Y):
    """Euclidean Gauss reduction after scaling by X,Y (integer dot products)."""
    def dot(v,w):
        return v[0]*w[0]*Y*Y+v[1]*w[1]*X*X
    v,w = (1,c),(0,m*m)
    while True:
        if dot(w,w)<dot(v,v): v,w = w,v
        n,t = dot(v,v),dot(v,w)
        if 2*abs(t)<=n: break
        q = (2*t+n)//(2*n)
        w = tuple(b-q*a for a,b in zip(v,w))
    assert 0<n<=dot(w,w) and 2*abs(t)<=n
    assert abs(cross(v,w))==m*m
    assert 3*n*dot(w,w)<=4*(m*m*X*Y)**2
    for a,b in (v,w):
        assert (b-c*a)%(m*m)==0 and gcd(a,(b-c*a)//(m*m))==1
        assert m*m%gcd(a,b)==0
    for i,j in product(range(-4,5),repeat=2):
        if i or j:
            vv = tuple(i*a+j*b for a,b in zip(v,w))
            assert dot(vv,vv)>=(dot(w,w) if j else n)
    return v,w


def basis_tests():
    ct = bad = 0
    for m in (1,2,3,5,13,25):
        for c in range(m*m):
            if gcd(c,m)>1: continue
            for X,Y in [(1,1),(2,7),(32,1),(1,64)]:
                v,_ = reduce_lattice(m,c,X,Y)
                ct += 1
                bad += int(gcd(*v)>1)
    v,w = reduce_lattice(25,126,1,1)
    assert gcd(*v)==5 and abs(v[0])==abs(v[1])==5
    i = next(x for x in range(625) if (x*x+1)%625==0)
    E = 126*pow(i*13,-1,625)%625
    assert ((E*v[0]*13)**2+v[1]**2)%625==0
    v,_ = reduce_lattice(13,5,1,8)
    D = next(x for x in range(169) if (x*x+1)%169==0)
    assert gcd(v[1],5)==5 and (v[0]**2+(D*v[1]//5)**2)%169==0
    assert reduce_lattice(5,7,1024,1)[0][1]==0
    print('[EXACT COMPUTATION] reduced bases',ct,'ambient nonprimitive',bad,
          'counterexample J=25 c=126; g0=5 and horizontal checks OK')


def local_data(xs,stats,fibers):
    pars = word(xs,stats,fibers)
    J,W,V,R,D,E,K,u,H,t,L = pars
    for M,x,s,T,C,B,A,F,Z in [(J,K,W,t,E,D*u,H*J,D,H*u),
                              (W,t,J,K,E,H*u,D*W,H,D*u)]:
        # s = c1*x mod M^2, s*T = c2*x mod V^2; A,F record unit scales.
        c1 = s*pow(x,-1,M*M)%(M*M)
        c2 = s*T*pow(x,-1,V*V)%(V*V)
        assert gcd(x,s)==gcd(s*T*x,V)==gcd(M,V)==1
        assert (c2*c2*F*F+A*A)%(V*V)==0
        assert ((C*T*V)**2+(Z*M)**2)%(s*s)==0
        X,Y = (1<<(q.bit_length()-1) for q in (x,s))
        v,w = reduce_lattice(M,c1,X,Y)
        delta = cross(v,w)
        a,b = cross(v,(x,s))//delta,cross((x,s),w)//delta
        assert tuple(a*r+b*p for p,r in zip(v,w))==(x,s)
        assert gcd(a,b)==1 and (a or abs(b)==1)
        assert max(abs(a)**2,abs(a*b))*M*M <= 16*X*Y
        g = gcd(v[1],V)
        assert gcd(g,M)==1
        assert ((C*v[0]*(V//g))**2+(B*(v[1]//g))**2)%(M*M)==0
        if g>1: stats['g0>1']+=1
        if not v[1]: stats['horizontal']+=1
    return tuple(q.bit_length()-1 for q in pars)


def rectangle(x,t,d,e):
    return [x**i*t**j for j in range(e+1) for i in range(d+1)]


def modular_tests():
    count,local = 0,Counter()
    # Both signs of the oriented basis, and both unit pivots at the SAME modulus.
    for V,U,a,K2,sign in [(2,1,2,0,1),(8,2,1,0,-1),(9,3,2,0,1),
                          (30,6,1,1,1),(30,5,2,2,-1),(25,1,5,1,-1),
                          (35,7,5,1,1),(65,13,1,0,-1),(15,0,1,1,1)]:
        J,c,b = 17,11,3
        K1,W1,W2 = 1,U,sign*J*J+U*K2
        delta = K1*W2-K2*W1
        A,B = a*W2+b*W1,c*(a*K2+b*K1)
        q = V*V
        xs = [i for i in range(1,1000) if gcd(W1*i+A,V)==1][:20]
        assert len(xs)==20 and gcd(c*J,V)==1
        for d,e in [(1,1),(2,1),(3,1),(6,1),(3,2),(4,3)]:
            n = (d+1)*(e+1)
            data = [(x,((c*K1*x+B)*pow(W1*x+A,-1,q))%q+q*(x**(d+2)+1))
                    for x in xs[:n]]
            mat = [rectangle(x,t,d,e) for x,t in data]
            val = det(mat)
            power = sum(min(i,j) for i in range(d+1) for j in range(e+1))
            assert 6*power==e*(e+1)*(3*d-e+1)
            assert val and val%q**power==0
            for p in primes(V):
                pe = p**(2*prev.v(V,p))
                up = W1%p==0
                assert gcd(A if up else W1,p)==1
                local['ascending' if up else 'descending']+=1
                if e==1:
                    out = [row[:] for row in mat]
                    for i in (range(d) if up else reversed(range(d))):
                        for row in out:
                            dest = d+1+i+int(not up)
                            row[dest] = (W1*row[d+2+i]+A*row[d+1+i]
                                         -c*K1*row[i+1]-B*row[i])
                            assert row[dest]%pe==0
                    assert det(out)==val*(A if up else W1)**d
                # Triangular polynomial basis with unit diagonal locally.
                changed = []
                for x,t in data:
                    G = (W1*x+A)*t-c*K1*x-B
                    row = []
                    for j in range(e+1):
                        for i in range(d+1):
                            v = min(j,d-i if up else i)
                            val0 = x**(i if up else i-v)*t**(j-v)*G**v
                            assert val0%pe**v==0
                            row.append(val0)
                    changed.append(row)
                assert det(changed)==val*(A if up else W1)**power
            sample = data[:d+2]
            vand = prod(y-x for (x,_),(y,_) in combinations(sample,2))
            raw = det([[x**i for i in range(d+1)]+[t] for x,t in sample])
            exact = det([[(W1*x+A)*x**i for i in range(d+1)]+[c*K1*x+B]
                         for x,t in sample])
            assert exact==(-1)**d*W1**d*c*a*delta*vand
            assert (raw*prod(W1*x+A for x,t in sample)-exact)%q==0
            count += 1
    for d in range(1,7):
        for V in (12,25,65):
            for n in (1,11,80):
                assert sum(1 for t in range(1,n+1) if gcd(t,V*V)==V)<=n//V
                for a in range(1,n+1):
                    assert gcd(a,V*V)**2<=gcd(a,V*V)**((d+1)*(d+2))
    # Polynomial branch: W divides a nonzero constant even with denominator losses.
    for U,A in [(1,9),(5,7),(12,25),(-3,15)]:
        C0 = (13*(A*A-2*A*U+3*U*U))**2+(7*2*U*U)**2
        for x in range(80):
            s,t = U*x+A,x*x+2*x+3
            if s:
                assert (U**4*((13*t)**2+14**2)-C0)%s==0 and C0>0
    print('[EXACT COMPUTATION] nonzero modular determinants',count,
          'local changes',dict(local),'signed Vandermondes and polynomial constants OK')


def projective_tests():
    # Three independent factors: fixed progression, inverse, smooth prime class.
    tested = 0
    for J,V,p in [(5,6,7),(13,15,2),(17,65,3)]:
        for d,e in [(2,1),(3,1),(4,2),(5,3)]:
            n = (d+1)*(e+1)
            h = p**2
            pts = []
            for i in range(1,n+1):
                W = 1+h*V*V*i
                K = 2*W+J**2*h*i
                t = 11*(2+J*J*h*i)+V*V*(h*i)**(d+2)
                assert gcd(W,p*V)==1 and (K-2*W)%(J*J*h)==0
                assert (t*W-11*K)%(V*V)==0
                pts.append((K,W,t))
            mat = [[K**i*W**(d-i)*t**j for j in range(e+1) for i in range(d+1)]
                   for K,W,t in pts]
            power = sum(min(i,j) for i in range(d+1) for j in range(e+1))
            val = det(mat)
            assert val and val%(J**(d*n)*V**(2*power)*h**comb(n,2))==0
            tested+=1
    # A quadratic implicit function, nonsingular on the chosen residue class.
    for p in (3,5,7):
        for d in (2,3):
            n = 2*(d+1)
            h = p**3
            data = [(1+h*i, (1+h*i)**2) for i in range(n)]
            M = [rectangle(x,t,d,1) for t,x in data]
            assert det(M) and det(M)%h**comb(n,2)==0
    for D in range(1,25):
        for e in range(1,D+1):
            weight = sum(min(i,j) for i in range(D+1) for j in range(e+1))
            assert 6*weight==e*(e+1)*(3*D-e+1)
    print('[EXACT COMPUTATION] projective CRT and smooth discs',tested,
          '+ 6 implicit quadratics; rectangular weights OK')


def conic_tests():
    def cols(t,W,V):
        return [t*t,t*W,W*W,t*V,W*V,V*V]
    for J in (2,5,13,25,65):
        c = 7
        rows = [(i+1,c*(i*i+1)+J*J*(i**4+3),i*i+1) for i in range(1,7)]
        D = det([cols(*row) for row in rows])
        trans = [cols(t,W-c*V,V) for t,W,V in rows]
        reduced = [cols(t,(W-c*V)//(J*J),V) for t,W,V in rows]
        assert D and D==det(trans)==J**8*det(reduced)
    print('[EXACT COMPUTATION] 5 nonzero conic shears, exact J^8 factor')


def gaussian_tests():
    for e in (1,2):
        n = 3*(e+1)
        # For every assignment of the noise degree, the sorted multiplicities
        # retain the x-cost and do not increase the noise-cost.
        for ds in product(*(range(j+1) for j in range(e+1) for _ in range(3))):
            cnt = [ds.count(j) for j in range(e+1)]+[0]*(2-e)
            i,t,v = sorted(cnt,reverse=True)
            assert i>=3 and 0<=v<=min(t,3*(e-1))
            assert t+2*v<=sum(ds) and i+t+v==n
            assert sum(comb(k,2) for k in cnt)==sum(comb(k,2) for k in (i,t,v))
        for g in range(1,18):
            for L in range(1,13):
                raw = sum(sorted(i*L+j*g for i in range(n) for j in range(e+1))[:n])
                exact = min(sum(comb(v,2) for v in vals)*L+(vals[1]+2*vals[2])*g
                            for vals in product(range(n+1),repeat=3)
                            if sum(vals)==n and vals[0]>=vals[1]>=vals[2]
                            and vals[2]<=3*(e-1))
                assert raw==exact
        for p in (3,5):
            data = []
            for k in range(1,n+1):
                s = p**2*k
                v = s**3+2*s+1
                row = rectangle(s,v,2,e)
                assert row==[s**i*sum(comb(j,b)*(1+2*s)**(j-b)*(s**3)**b
                                      for b in range(j+1)) for j in range(e+1) for i in range(3)]
                data.append(row)
            assert det(data) and det(data)%p**(2*comb(n,2))==0
    for q in (Q(5,7),Q(16,25)):
        for m in range(1,21):
            for X in range(m,2*m+1):
                C = 3*(q*m+(X-m)/q)/4
                assert C*C>=Q(9,4)*m*(X-m)
                for g in range(1,X+1):
                    if C>g: continue
                    knots = (Q(0),Q(7,10),Q(8,11),Q(11,15),Q(4,5),Q(1))
                    L = max((i+j)*C-i*j*g for i,j in zip(knots,knots[1:]))
                    assert C*C<=g*L
    for n in (6,9,30,150):
        for L,g in [(4,7),(5,2),(13,17)]:
            vals = sorted(i*L+j*g for i in range(n) for j in range(n))
            assert 9*(2*sum(vals[:n])+n*(L+g))**2>=32*n**3*L*g
    print('[EXACT COMPUTATION] HB21/22 noise assignments 8+216; prime discs, '
          'weight integrals and secants OK')


def ceil_loss(count,bound):
    """Smallest e with count <= 2^(bound+e), no floating logarithms."""
    k = bound.denominator
    bits = (count**k-1).bit_length()
    return -((bound.numerator-bits)//k)


def audit(boxes,label):
    old_rows,old_cases = lp.old.bounds()
    rows,cases = lp.bounds()
    assert rows==old_rows and all(cases[t]==v for t,v in old_cases.items())
    menus = {t:vs for t,vs in cases.items() if t not in old_cases}
    assert len(menus)==41
    results = {}
    for name,vs in menus.items():
        losses = []
        for box,count in boxes.items():
            p = box+(0,)
            # Evaluate every alternative, including structural guards.
            values = [(f[-1],f.dot(p)) for f in vs]
            if any(not a and v<=0 for a,v in values): continue
            assert all(a==1 or a==0 for a,v in values)
            bound = lp.B.dot(p)+max(-v for a,v in values if a)
            loss = ceil_loss(count,bound)
            assert loss<=8,(label,name,box,count,bound,loss)
            losses.append(loss)
        results[name] = len(losses),max(losses,default=None)
    for box,count in boxes.items():
        p = box+(0,)
        bound = lp.B.dot(p)+Q(377,5397)*lp.S.dot(p)
        assert ceil_loss(count,bound)<=4
        for cap,eta in [(Q(1,3),Q(2,353)),(Q(41,120),Q(7,14120)),(lp.THETA,Q(0))]:
            if lp.B.dot(p)<=cap*lp.N.dot(p):
                assert ceil_loss(count,lp.B.dot(p)-eta*lp.N.dot(p))<=4
    print('[EXACT COMPUTATION]',label,sum(boxes.values()),'words',len(boxes),'boxes',
          len(results),'menus',sum(map(len,menus.values())),'alternatives')
    groups = defaultdict(list)
    for name,key in results.items(): groups[key].append(name)
    for key,names in groups.items():
        print('  (applicable,worst ceiling log loss)',key,','.join(names))


def main():
    if not __debug__: raise RuntimeError('assertions required')
    basis_tests(); modular_tests(); projective_tests(); conic_tests()
    prev.bilinear_tests(); prev.cubic_tests(); gaussian_tests()
    stats,fibers,boxes = Counter(),defaultdict(set),Counter()
    for x,y,n in combinations(range(2,113),3):
        if (n*n+y*y)*(y-1)**2>=y*y*n*n: continue
        if (y*y*n*n+x*x*(n*n+y*y))*(x-1)**2>=x*x*y*y*n*n: continue
        boxes[local_data((x,y,n),stats,fibers)]+=1
    assert (sum(boxes.values()),len(boxes))==(9401,526)
    audit(boxes,'exhaustive')
    extra = Counter()
    for xs in [(5,35,217),(5,35,224),(5,35,231),(29,123,1189),(5,25,5450),
               (25,90,10800),(125,1025,246000),(125,985,147750)]:
        extra[local_data(xs,stats,fibers)]+=1
    assert (sum(extra.values()),len(extra))==(8,7)
    audit(extra,'targeted')
    print('[EXACT COMPUTATION] word-fiber coverage',dict(stats))

if __name__=='__main__': main()
