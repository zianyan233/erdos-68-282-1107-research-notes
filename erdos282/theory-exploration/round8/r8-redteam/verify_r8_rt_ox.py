# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Task 048. Standalone exact controls; no report imports, input files or writes."""
from fractions import Fraction as F
from math import gcd, isqrt
from collections import defaultdict, Counter
from itertools import product

if not __debug__:
    raise RuntimeError("run without -O")


class Poly:
    """Sparse Q-Laurent polynomials, integer exponents, division only by monomials."""
    def __init__(self, terms):
        self.d = {m: F(c) for m, c in terms.items() if c}

    @staticmethod
    def of(x):
        if isinstance(x, Poly):
            return x
        return Poly({(): x})

    def __add__(self, other):
        d = self.d.copy()
        for m, c in Poly.of(other).d.items():
            d[m] = d.get(m, 0) + c
        return Poly(d)

    __radd__ = __add__

    def __neg__(self):
        return Poly({m: -c for m, c in self.d.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        d = defaultdict(int)
        for m, c in self.d.items():
            for n, e in Poly.of(other).d.items():
                powers = Counter(dict(m))
                powers.update(dict(n))
                key = tuple(sorted((i, j) for i, j in powers.items() if j))
                d[key] += c*e
        return Poly(d)

    __rmul__ = __mul__

    def __pow__(self, n):
        assert isinstance(n, int)
        if n < 0:
            (m, c), = self.d.items()
            return Poly({tuple((i, n*j) for i, j in m): c**n})
        ans = Poly.of(1)
        for _ in range(n):
            ans *= self
        return ans

    def __truediv__(self, other):
        return self * Poly.of(other)**-1

    def __rtruediv__(self, other):
        return other * self**-1

    def sub(self, **values):
        out = Poly.of(0)
        for mon, c in self.d.items():
            term = Poly.of(c)
            for i, j in mon:
                term *= (Poly.of(values[i]) if i in values else var(i))**j
            out += term
        return out


def var(i):
    return Poly({((i, 1),): 1})


def eq(a, b):
    diff = (Poly.of(a)-b).d
    assert not diff, diff


def formal_o():
    x, s, z, q, Z, w, a, b, k, r = map(var, "xszqZwabkr")
    # Substitute z=1/x, q=1/(x+s), Z=s/(x(x+s)) after clearing.
    den = x*(x+s)
    def clear(poly, n):
        out = 0
        for mon, coeff in poly.d.items():
            powers = dict(mon)
            i, j, h = (powers.pop(t, 0) for t in "zqZ")
            assert n >= max(i+h, j+h)
            out += Poly({tuple(powers.items()): coeff})*x**(n-i-h)*(x+s)**(n-j-h)*s**h
        eq(out, 0)
    eq(((-s-x)+(-s-x)**2/s)*s, den)
    clear(z-q-Z, 1)
    clear(z*q-Z/s, 1)
    clear(q*q-Z*Z+z*z-2*Z/s, 2)
    clear((-z*z+w*z)-(-Z*Z+(w-2/s)*Z)-q*q-w*q, 2)
    H = [Poly.of(2), -Z]
    for i in range(2, 15):
        h = -Z*H[-1]+Z/s*H[-2]
        clear(h-(-z)**i-q**i, i)
        rem = h-(-1)**i*(Z**i+i*Z**(i-1)/s)
        assert all(dict(m).get("Z", 0) <= i-2 for m in rem.d)
        H.append(h)
    eq(b*(b+a+r)+a*k, (b+k)*(b+a)+b*(r-k))
    print("O symbolic (1), moving boundary, involution, (5)-(6) orders 2..14, (8)")


def ordp(x, p):
    assert x
    t = 0
    while x % p == 0:
        t += 1
        x //= p
    return t


def odd(a, b, count):
    start = F(a, b)
    weighted = correction = weight = F(0)
    rows = []
    for _ in range(count):
        assert b > 3*a and b % 2 and gcd(a, b) == 1
        n = 2*((b+a-1)//(2*a))+1
        d = a*n-b
        assert 0 <= d < 2*a and n % 2
        left = F(a, b)-F(1, n)
        if not left:
            assert a == 1 and n == b and len(rows)+1 == count
            rows.append((a, b, n, 0, None))
            break
        g = d//left.numerator
        assert g == gcd(d, b*b) == gcd(d, b*n)
        rows.append((a, b, n, d, g))
        weighted += F(1, n*n)+weight/n
        weight -= F(2*a, d)
        correction += F(1, n*n)-F(2*a, b*n)
        assert weighted+weight*left == correction == left**2-start**2
        a, b = left.numerator, left.denominator
    return rows


def replays():
    end = [(2,3,1), (3,4,1), (4,5,1), (5,6,3), (2,1,1), (1,0,None)]
    for a, b, p, front in [(14,5851,3,[(i,i+1,1 if i < 17 else 9) for i in range(14,18)]),
                            (97,581,7,[(97,98,49)])]:
        rows = odd(a,b,len(front)+len(end))
        assert [(A,d,g) for A,B,n,d,g in rows] == front+end
        _, B,n,d,g = rows[len(front)-1]
        assert ordp(B,p) == ordp(n,p) == 1 and B*n//g % p
        if p == 3:
            assert rows[0][2] == 419 and (B % 9,n % 9) == (3,6)
        else:
            assert rows[1][:2] == (2,83)
    # Same squared fee: unequal orders leave 3 in b'; overpayment in d moves 3 to a'.
    for a,b,n,d,A,B in [(11,81,9,18,2,81),(14,183,15,27,3,305)]:
        assert odd(a,b,1)==[(a,b,n,d,9)]
        assert (d//9,b*n//9)==(A,B)
    rows = odd(19521,16813829,5)
    assert [r[0] for r in rows] == [19521,38,69,118,203]
    assert [r[4] for r in rows] == [863,1,1,1,9]
    kk = [d-a for a,b,n,d,g in rows[1:]]
    assert kk == [31,49,85,193] and {k % 9 for k in kk} == {4}
    assert all(0 < d-a < a for a,b,n,d,g in rows)
    a,b,n,d,g = rows[-1]
    assert (b%9,n%9) == (6,3) and b*n//g % 3
    assert d//g == 44 > 38 and d == 38+sum(kk)
    print("O replays 14/5851, 97/581 through equality; cap-negative control:", rows)
    # Exhaust every capped maximum and length in a finite box.
    for p in (3,19):
        for c in range(2,151):
            for K in range(1,c):
                assert c+(2*p-2)*K < p*p*c


def blocks():
    for p in (3,5,7,19):
        B, D = [], []
        for t in range(p):
            y = t
            critical = []
            for A in range(1,p):
                if (2*y+A+1) % p == 0:
                    critical.append(A)
                y = y*(y+A+1)*pow(A,-1,p) % p
            if y == p-1:
                B.append(t)
                if t != p-1:
                    assert not critical
                else:
                    assert critical == [1]
            if not y:
                D.append(t)
                if p in (5,7):
                    assert critical == [p-1]
        if p in (3,19):
            assert B == [p-1] and D == list(range(p-1))
        else:
            assert B == list(range(1,p-2))+[p-1] and D == [0,p-2]
        # affine perturbation for every unit lift, not just A+p
        for a in range(1,p*p):
            if a % p == 0:
                continue
            inv = pow(a,-1,p*p)
            for y,e in product(range(p),repeat=2):
                t = p*y-1
                out = t*(t+a+1+p*e)*inv
                assert (out+1-p*((a-1)*y-e)*inv) % (p*p) == 0
        print("O block",p,"B",B,"D",D)
    for e0,e1,e2,y in product(range(3),repeat=4):
        t = -1+3*y
        for A,e in [(1,e0),(2,e1)]:
            t = t*(t+A+1+3*e)*pow(A,-1,9) % 9
        assert (t+1+3*e2-3*(e2+e1-2*e0)) % 9 == 0


def hensel(p, digits, fun, target, initial=None):
    x, base = (0,1) if initial is None else (initial,p)
    assert (fun(x)-target) % base == 0
    while base < p**digits:
        hit = [x+j*base for j in range(p) if (fun(x+j*base)-target) % (p*base) == 0]
        assert len(hit) == 1
        x, base = hit[0], base*p
    return x


def suffix(p,E,k):
    # Lift the *whole* p^2-1 row suffix backwards. Precision spent only at p-heads.
    a_last = p**(2*E)*(2*p+1)-k
    heads = [a_last-i*k for i in reversed(range(p*p-1))]
    assert heads[0] > k and heads[0] % p == k % p
    stop = p*(p-1)
    digits = 3*E+5
    b = p**E
    for i in reversed(range(stop)):
        a = heads[i]
        if not a % p:
            assert ordp(a,p) == 1
            x = hensel(p,digits,lambda y: (-k+p*y)*(a//p+y), b*(a//p))
            digits += 1
            b = (-k+p*x) % p**digits
        else:
            t = 1
            for A in range(1,i%p+1):
                t = t*(t+A+1)*pow(A,-1,p) % p
            b = hensel(p,digits,lambda y: y*(y+a+k), a*b, t*k % p)
    loss = 0
    for i,a in enumerate(heads):
        d = a+k
        g = p**(2*E) if i == len(heads)-1 else 1
        assert gcd(a,b,p) == 1
        assert min(ordp(d,p),2*ordp(b,p)) == ordp(g,p)
        s = ordp(a*g,p)
        loss += s-ordp(2*b+d,p)
        if g > 1:
            assert ordp(b,p) == ordp(b+d,p) == E
        assert b*(b+d) % p**s == 0
        digits -= s
        b = b*(b+d)//p**s*pow(a*g//p**s,-1,p**digits) % p**digits
    assert b % p and loss == p-1+E
    return loss


def disk(p, b, h, d, divisor, depth):
    # Image differences modulo p^(depth+2); compare every residue of two free digits.
    mod = p**(depth+2)
    s = ordp(divisor,p)
    inv = pow(divisor//p**s,-1,mod)
    got = set()
    for i in range(p*p):
        x = i*p**h
        num = x*(2*b+d+x)
        assert num % p**s == 0
        got.add(num//p**s*inv % mod)
    assert got == set(range(0,mod,p**depth))


def switches():
    for p in (5,7):
        for k in (1,3):
            print("O lifted suffix p,k",p,k,"loss", [suffix(p,E,k) for E in (1,2,3)])
    for p in (3,5,7,19):
        for q,h in product(range(1,4),range(1,6)):
            H = max(q,h)
            disk(p,1,H,2*p**q-1,p**q,H-q)
            for E in range(h):
                disk(p,p**E,h,p**(2*E+q),p**(2*E),h-E)
    rank = {(2,3):4,(4,3):1,(4,5):2,(4,7):5,(8,3):3,(8,5):5,(8,7):5}
    wanted = [[(4,1,5)],[(2,1,1)],[(2,3,1),(4,1,3)],
              [(2,3,3),(2,5,1),(4,3,3)],[(4,1,5)],[(2,1,3),(8,1,3)],
              [(2,3,3),(2,5,1),(4,3,3)]]
    edges = defaultdict(set)
    for A in (2,4,8):
        for M in range(3,min(2*A,8),2):
            for raw in range(2,2*M,2):
                if gcd(raw,M)>1 or not any((A*n*n+raw)%M == 0 for n in range(M)):
                    continue
                C = raw & -raw
                v = raw//C
                mod = min(2*C,8)
                star = (C-(1+raw)*pow(M*v,-1,mod)) % mod
                for y in range(1,16,2):
                    assert (M*v*(C-star)-y*(y+raw)) % mod == 0
                assert star==1 or rank[C,star]<rank[A,M]
                if A in (2,4) and M <= 5:
                    assert C in (2,4)
                edges[A,M].add((C,v,star))
    assert set(edges)==set(rank) and [sorted(edges[t]) for t in rank]==wanted
    assert sum(map(len,edges.values()))==13
    for r,h in product(range(2,8),range(1,10)):
        A = 2**r
        H = max(h,r+1)
        j = H-r
        for b in range(1,2**min(h,5),2):
            d = (A-b)%(2*A)
            if h<=3:
                d %= 8
                assert d in (1,3,5,7) and (A-b-d)%2**h==0
            disk(2,A-d,H,d,A,j)
        for C,v in product((4,8,16,32),(1,3,5)):
            depth = max(3,h-r+1)
            for y in range(1,16,2):
                disk(2,y,max(j,2),v*C,7*v,depth)
                if j == 1:
                    assert (y*(y+v*C)-1-v*C)%8==0
    print("O 13/13 dyadic edges and strict drops; odd and dyadic image controls")


def formal_x():
    # Local identity in free symbols; do not constrain successor to be a square.
    for names in ("axym","bXYz","cZWw"):
        a,x,y,m = map(var,names)
        n = (x*x+y*y)/(2*a)
        b = (y*y-x*x)/2
        A,B = x*y,b*n
        D = A*m-B
        K = 4*a*x*m-y**3
        s = (K*K+x**6)/(2*a)
        eq(a*n-b,x*x)
        eq(a*n+b,y*y)
        eq(A*A,(a*n)**2-b*b)
        eq(B,(y**4-x**4)/(4*a))
        eq(K*y,4*a*D-x**4)
        eq(n,(x*x+b)/a)
        eq(m,(y**3+K)/(4*a*x))
        eq(D,(K*y+x**4)/(4*a))
        eq(n*K*K,s*x*x-4*x**4*D+8*a*D**2)
        eq(s,8*a*x*x*m*m-4*x*y**3*m+a*a*n**3+3*b*b*n)
        eq(s,8*a*x*x*m*m-4*x*y**3*m+4*a*a*n**3-3*A*A*n)
        # Write X^2=D, L^2=R, eliminating 2s_1 xy. Works for arbitrary R.
        R = var("R")
        S = (D**3+R)/(2*A)
        eq(2*S*A,D**3+R)
        eq(D*(4*S*x*(K*K+x**6)-s*K*D**2),2*s*S*x**5+s*K*R)
    # Independent generators r=sqrt(d), y=sqrt(E); c arbitrary.
    r,y,a,c,m = map(var,"ryacm")
    d,E = r*r,y*y
    b,n,A = (E-d)/2,(E+d)/(2*a),r*y/c
    D = A*m-b*n/c
    Pm = A*m+b*n/c
    t = 4*a*m*r-y**3
    j = (t*t+d**3)/(2*a)
    eq(4*a*b*n,E*E-d*d)
    eq(t*y,4*a*c*D-d*d)
    eq(j,8*a*d*m*m-4*c*A*E*m+a*a*n**3+3*b*b*n)
    eq(2*a*c*Pm,E**2+2*a*c*D-d*d)
    e, ep = d/a,D/A
    eq(2*j,a*a*e*(e**2+(4*ep-e*r/y)**2))
    eq(j,8*a*a*n*m*m+a*a*n**3+3*b*b*n-8*m*m*a*b-4*m*n*c*a*A-4*m*c*b*A)
    f,v = 4*a*m,r*y
    eq(r**3*t,f*d**2-d*E*v)
    eq(r*t**3,f**3*d**2-3*f*f*d*E*v+3*f*d*E**3-E**4*v)
    # Eq (7) with independent roots and cancellations: use only the E1 transport
    # checked above and c_i*a_{i+1}=sqrt(d_i E_i). No squaring away signs.
    x,Y,h,C,T2 = map(var,"xYhCT")
    d1,E1,d2 = x*x,Y*Y,h
    A2 = x*Y/C
    j2 = (T2**2+h**3)/(2*A2)
    t0,t1 = (4*a*c*d1-d*d)/y,(4*A*C*d2-d1*d1)/Y
    V0,V1 = d*d/(4*a*c*d1),d1*d1/(4*A*C*d2)
    R0,U2 = 2*a*c*E1/E**2,T2*T2/d2**3
    P,T = c**3*x*t1**3,64*j2*C*C*r**3*t0
    eq(P*(1+U2)*R0*(1-V0),T*(1-V1)**3)
    scale,xx = map(var,"sX")
    eq((r**3*t).sub(r=scale*xx,y=scale*var("Y"),m=m),
       scale**4*xx**3*(4*a*m*xx-scale**2*var("Y")**3))
    eq((r*t**3).sub(r=scale*xx,y=scale*var("Y"),m=m),
       scale**4*xx*(4*a*m*xx-scale**2*var("Y")**3)**3)
    print("X symbolic (3)-(5) all shifts, (6)-(8), (10), both radical-free products")


def square(n):
    return isqrt(n)**2 == n


def root(q):
    # ceiling of sqrt(den/num), including equality
    return 1+isqrt((q.denominator-1)//q.numerator)


def sqfrac(q):
    return square(q.numerator) and square(q.denominator)


def edge(a,b):
    assert gcd(a,b)==1
    q = F(a,b)**2
    n = root(q)
    q1 = q-F(1,n*n)
    assert q1 > 0 and sqfrac(q1)
    A,B = isqrt(q1.numerator),isqrt(q1.denominator)
    m = root(q1)
    D = A*m-B
    assert 0<D<A and m>n
    d,E = a*n-b,a*n+b
    g,f = gcd(n,b),gcd(d,E)
    H = f//g
    c = b*n//B
    x,y = isqrt(d//f),isqrt(E//f)
    assert H in (1,2) and f==g*H and a%2
    assert (f*x*x,f*y*y)==(d,E) and gcd(x,y)==1
    assert c*c==gcd(d*E,(b*n)**2) and c*A==f*x*y
    assert c%g==g*g%c==0
    k = 4*a*m*x-f*y**3
    assert f*y*k==4*a*c*D-d*d and k
    j = 8*a*d*m*m-4*c*A*E*m+a*a*n**3+3*b*b*n
    assert 2*a*j==f*k*k+d**3 and j>0
    J = F((H*k)**2+g*g*H**4*x**6,a)
    assert J%(2*H**3)==0 and j==g*J/(2*H)
    U,V,R = F(f*k*k,d**3),F(d*d,4*a*c*D),1+F(2*a*c*D-d*d,E*E)
    assert (V<1)==(k>0) and R*E*E==2*a*c*(A*m+B)
    assert 2*j==a*d*(F(d,a)**2+(F(4*D,A)-F(d*x,a*y))**2)
    if f==1:
        assert n%4==a%4==j%4==1 and b%4==0
        assert (k-4*x*m+y**3)%16==(k*k-y**6-8*m)%16==(j-n+4*m)%8==0
        assert all(gcd(u,v)==1 for u,v in [(x*y,a*b*n),(k,a*x),(j,k*x)])
        assert gcd(k,y)==gcd(m,y) and gcd(k,m)==gcd(y**3,m)
        assert (j*y-2*k*D)%x==0 and (4*a*D-x**4)%abs(k)==0
        assert (n*k*k-j*x*x+4*x**4*D-8*a*D*D)==0
    return A,B,n,m,c,g,H,f,x,y,k,j,U,V,R


def ordinary():
    a,b = 421,22680
    rows = []
    for A,B in ((29,22680),(41,657720),(811,5275572120)):
        r = edge(a,b)
        assert r[:2]==(A,B)
        rows.append(r)
        a,b = A,B
    assert [r[2] for r in rows]+[rows[-1][3]]==[54,783,16042,6505022]
    assert [r[4] for r in rows]==[54,27,2]
    r,s,u = rows
    P = r[4]**3*s[7]**2*s[8]*s[10]**3
    T = 64*u[11]*s[4]**2*r[7]**2*r[8]**3*r[10]
    assert F(P,T)==(1-s[13])**3/((1+u[12])*r[14]*(1-r[13]))
    assert P-T == -110772988083720
    print("X four P,T,difference",P,T,P-T,"V0,V1",r[13],s[13])
    r = edge(101,3864)
    assert r[10]==-13 and r[13]==F(625,404)
    assert edge(*r[:2])[:4]==(183,3298568,197,18025)
    assert edge(85,539)[13]==F(112,85)
    q = F(81,6272)
    n = root(q)
    q1 = q-F(1,n*n)
    m = root(q1)
    assert q==2*F(9,112)**2 and q1==2*F(17,1008)**2 and (n,m)==(9,42)
    G = q.denominator*n*n//q1.denominator
    coeff = 0
    for weight,D in [(-8*m*m,81*6272),(-4*m*n,G*81*q1.numerator),
                     (-4*m,G*6272*q1.numerator)]:
        if not square(D):
            assert D==2*isqrt(D//2)**2
            coeff += weight*isqrt(D//2)
    assert coeff==-7272384
    print("X negative t controls, class 2 coefficient",coeff)


def scan():
    types = Counter()
    pairs = triples = primitive = 0
    for a in range(3,200,2):
        for n in range(4,150):
            for b in range(a*(n-1)+1,a*n):
                v2 = (a*n)**2-b*b
                if gcd(a,b)!=1 or not square(v2) or b*n%isqrt(v2)==0:
                    continue
                A,B,_,m,c,g,H,f,x,y,k,j,U,V,R = edge(a,b)
                pairs += 1
                types[H,g>1,c>g] += 1
                if sqfrac(F(A,B)**2-F(1,m*m)):
                    triples += 1
                    primitive += int(f==1 and B%2==0 and gcd(m,B)==1)
    assert (pairs,triples,primitive,len(types))==(1974,33,0,6)
    print("X scan",pairs,triples,primitive,dict(types))
    # Solve for D by one CRT on the two congruences rather than a two-stage update.
    for t in range(7,200,4):
        x,k = 2*t*(t**8//2048)+1,t**3
        a = (k*k+x**6)//2
        L = k*x
        residue = (x**4-t*k)*pow(4*a,-1,L)%L
        D = k*x**3//16
        D += (residue-D)%L
        y,rem = divmod(4*a*D-x**4,k)
        assert not rem
        b = (y*y-x*x)//2
        row = edge(a,b)
        assert row[7:12]==(1,x,y,k,1)
        A,B,_,m = row[:4]
        assert A*m-B==D and not sqfrac(F(A,B)**2-F(1,m*m))
    print("X 49 extremal pairs, no third square")


def modular():
    # Simultaneously impose both successive columns via the set of allowed vertices.
    expected = {2:[[1]]*3,4:[[1]]*3,8:[[1,5]]*3,16:[[1,5,9,13],[5,13],[5,13]],
                3:[[2]]*3,9:[[2,5,8]]*3,5:[list(range(5)),[0,2,3],[0,2,3]],
                7:[list(range(1,7))]*3}
    for q, want in expected.items():
        sq = {i*i%q for i in range(q)}
        vertices = defaultdict(list)
        for a,b,n in product(range(q),repeat=3):
            if gcd(a,b,q)>1 or gcd(n,q)>1:
                continue
            if q%2==0 and (a%4!=1 or n%4!=1 or b%4):
                continue
            if (a*n-b)%q in sq and (a*n+b)%q in sq:
                vertices[b].append((a,n))
        links = defaultdict(list)
        for b,vs in vertices.items():
            for a,n in vs:
                B = b*n%q
                for A,m in vertices.get(B,()):
                    if (A*A+b*b-(a*n)**2)%q:
                        continue
                    s = (8*a*(a*n-b)*m*m-4*A*(a*n+b)*m+a*a*n**3+3*b*b*n)%q
                    links[s].append(((a,b,n),(A,B,m)))
        out = [[],[],[]]
        for s,arcs in sorted(links.items()):
            starts = {v for v,w in arcs}
            for step in out:
                if starts:
                    step.append(s)
                starts = {v for v,w in arcs if w in starts}
        assert out==want
        print("X projection",q,out)
    # Divided formulas checked at higher precision via integers.
    for x,y,a,m in product(range(1,32,2),range(1,32,2),range(1,16,4),range(16)):
        b = (y*y-x*x)//2
        n = (x*x+b)*pow(a,-1,32)%32
        K = 4*a*x*m-y**3
        s = ((K*K+x**6)//2)*pow(a,-1,16)%16
        assert (K*K-y**6-8*m)%16 == (s-n+4*m)%8 == 0
        if a%8==n%8==x*y%8==1 and m%4==1:
            assert b%8==0 and (s-n-4)%16==0
    count = 0
    for a,n,x,y,X,Y,m in product(range(1,3),repeat=7):
        b = (y*y-x*x)*2%3
        if (2*a*n-x*x-y*y)%3 or (X*X-x*y*m+b*n)%3 or (Y*Y-x*y*m-b*n)%3:
            continue
        K = 4*a*x*m-y**3
        assert (K*y-a+1)%3==0 and (K*K+x**6-4*a)%3==0
        count += 1
    assert count
    # Diagonal is an integral solution before reducing to any p^k.
    a=n=x=y=m=X=Y=1
    b=0
    K=4*a*x*m-y**3
    assert K==3 and K*K+x**6==2*a*5 and K*y==4*a*X**2-x**4
    assert (a*n-b,a*n+b,x*y,b*n,m)==(x*x,y*y,a,b,n)
    for p in (3,8):
        for n,B,A in product(range(p),repeat=3):
            if n*n%p==B%p==1:
                assert (A*n*n-B)%p==(A-1)%p
    print("X mod 16, mod 3, diagonal s=5, recurrence controls")


def exponents(L):
    H = 1/(L-1)-1
    u = F(3,2)+H/3
    t = 2*H/3-L*(2*L-3)
    low,high = 4+u*(2*L-6),4+L*(2*u-6)
    errors = (L*high,2*L*L*t,4*(1-L)-low)
    gap = 5*H+14-5*L+L*L*(7-6*L)
    assert gap*(L-1)==-6*L**4+13*L**3-12*L**2+14*L-4
    return H,u,t,low,high,errors,gap


def threshold():
    L = F(208,125)
    H,u,t,l,q,errors,gap = exponents(L)
    assert (H,u,t)==(F(42,83),F(277,166),-F(270324,1296875))
    assert (l,q)==(-F(4759,10375),-F(4468,10375))
    assert errors==(-F(929344,1296875),-F(23390595072,20263671875),-F(22797,10375))
    assert 1-L<t<0 and max(errors)<l<=q<0 and 7-6*L<0
    assert gap==-F(8472676,162109375)
    print("X H,u,t,l,q,errors,gap",H,u,t,l,q,*errors,gap)
    left,right = F(3,2),F(5,3)
    for _ in range(80):
        mid = (left+right)/2
        if exponents(mid)[-1]>0:
            left = mid
        else:
            right = mid
    scale = 10**15
    k = (scale*left)//1
    assert k==scale*right//1==1662781059771628
    a,b = F(k,scale),F(k+1,scale)
    assert exponents(a)[-1]>0>exponents(b)[-1]
    # Outward rational bounds for auxiliary inequalities on [a,208/125].
    hmax,umax,tmax = exponents(a)[:3]
    lmin,qmax = 4+umax*(2*a-6),4+a*(2*umax-6)
    assert 1-a<t<=tmax<0 and L<u<=umax<3 and qmax<0
    assert max(a*qmax,2*a*a*tmax,4*(1-a)-lmin)<lmin
    print("X strict threshold between",a,b)


if __name__ == "__main__":
    formal_o()
    replays()
    blocks()
    switches()
    formal_x()
    ordinary()
    scan()
    modular()
    threshold()
    print("[EXACT COMPUTATION] R8-RT-OX PASS")
