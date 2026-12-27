# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Run with python3 -B. Only stdlib dependencies. Read the lab LP as input.
No track imports, downloads, file writes or external solver. Run anywhere in repo.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, gcd, isqrt, lcm, prod
from pathlib import Path
import sys
from time import monotonic

if not __debug__:
    raise SystemExit("Enable assertions")
sys.dont_write_bytecode = True


def arc():
    # Noisy columns correspond to x^i v^j with j>0. Use only one delta
    # from every remaining v; the unused stronger tangency is harmless.
    noise = sorted(i+j-1 for j in range(1, 4) for i in range(4-j))
    ex = [comb(10-i, 2)+sum(noise[:i]) for i in range(7)]
    assert ex == [45, 36, 29, 23, 19, 16, 14]
    for mu in (Q(3, 2), Q(70, 43), Q(2), Q(3)):
        width = max((10-i*mu)/ex[i] for i in range(7))
        assert width == max(Q(2, 9), (10-mu)/36, (10-2*mu)/29)
        assert 3*width < 1 and 2*width < mu
    # Nonprimitive vectors in the J^2 shear lattice; actual nonzero determinant.
    def det(mat):
        a = [list(map(Q, r)) for r in mat]
        v = 1
        for i in range(len(a)):
            j = next(j for j in range(i, len(a)) if a[j][i])
            if i != j:
                v = -v
                a[i], a[j] = a[j], a[i]
            v *= a[i][i]
            for row in a[i+1:]:
                t = row[i]/a[i][i]
                for k in range(i, len(a)):
                    row[k] -= t*a[i][k]
        return v
    for J in (1, 5, 25, 65):
        pts = [(2, 2*(i+1), 2*(7*(i+1)+J*J*(j+1)))
               for i in range(4) for j in range(4-i)]
        m = [[t**(3-i-j)*v**i*w**j for i in range(4) for j in range(4-i)]
             for t,v,w in pts]
        assert abs(det(m)) == J**20*2**30*prod(
            (1, 1, 2, 6)[i]*(1, 1, 2, 6)[j] for i in range(4) for j in range(4-i))
    # Direct quartic test over every W,V,K in the pad-2 bins, solve for t via CRT roots.
    hits = set()
    roots = {v:[a for a in range(v*v) if (a*a+1)%(v*v)==0] for v in range(3,128,2)}
    for i in range(3,7):
        lo = max(2, 2**max(0, i*1978537//2804050-2))
        hi = 2**(i*1978537//2804050+3)
        for v in range(2**i+1, 2**(i+1), 2):
            for w in range(lo|1, hi, 2):
                if gcd(v,w)>1:
                    continue
                for k in range(1, 2**(i*584334//2804050+3)):
                    if gcd(k,v*w)>1:
                        continue
                    for a,b in product(roots[w],roots[v]):
                        t0 = a*pow(v,-1,w*w)%(w*w)
                        t = t0+w*w*((b*k*pow(w,-1,v*v)-t0)*pow(w*w,-1,v*v)%(v*v))
                        for tt in range(t,hi,(w*v)**2):
                            if tt >= lo and gcd(k,tt)==1:
                                A = Q((k*tt*v)**2+(tt*w)**2+k*k,(w*v)**2)
                                assert A.denominator == 1
                                hits.add((tt,w,v,k,int(A)))
    assert hits == {(14,5,13,1,9),(24,13,17,7,169),(12,5,61,11,697)}
    print("A: determinant/width tests; independent CRT hits", sorted(hits))


def certificates():
    # Read the fixed Phase 3 menu; its simplex is only a certificate supplier.
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]/"scripts"))
    import lp_phase3 as lp
    j,w,y,k,a,b,c,u,h,z,l,r = lp.axes
    n = k+l+b+a+w+z+y
    B = h+l+a+b+c+z+u
    S = j+w+y+k
    E = w+z+y-2*(b+c+y-a-u-w)-2*j
    M = 2*(a+w+z-j-h-c)
    A = 2*(b+c+z-j-k-w)
    off = A+j+k-z
    assert (S,n,B,A)==(lp.S,lp.N,lp.B,lp.A1)
    base, menu = lp.bounds()
    costs = [lp.zero,E/4,(14*E-M)/48,E/3-A/2]
    old = [r-off-f for f in costs]+[43*M-70*E]
    new = old[:-1]+[r-off-E/12-3*(10*E-2*M)/116,2*M-3*E]
    edge = (0,1002486,1448398,0,0,0,55331,0,0,1190582,0,0)
    assert [f.dot(edge) for f in old] == [703728,43983,Q(184783,8),67495,-883218]
    assert min(f.dot(edge) for f in new) == Q(651438,29)
    assert 310*base['G']+1190*menu['Wlat+'][0]+2137*menu['Vlat+'][0]+570*menu[
        'resVlat'][0]+1500*menu['P_JV7_10_2'][8] == (
        5397*r-377*S+1257*k+2120*a+377*b+3067*u+310*h+310*l)

    def certify(label, add, obj, norm, val, witness, extra):
        rows, cases = {**base,**extra}, {**menu,'TA':add}
        assert min(witness[:-1])>=0 and norm.dot(witness)>0
        assert obj.dot(witness)==val*norm.dot(witness)
        assert max(f.dot(witness) for f in rows.values())<=0
        assert all(min(f.dot(witness) for f in fs)<=0 for fs in cases.values())
        todo, leaves, nodes, mult = [rows], 0, 0, Q(0)
        while todo:
            cur = todo.pop()
            nodes += 1
            v,x,d,_ = lp.simplex(cur,norm,obj)
            if v <= val:
                # Sign test in the opposite direction at the requested bound,
                # coefficient by coefficient; no reliance on returned slack.
                assert all(t>=0 for t in d.values())
                for i in range(12):
                    err = obj[i]-val*norm[i]-sum(t*cur[name][i] for name,t in d.items())
                    assert err==0 if i==11 else err<=0
                leaves += 1
                mult = max(mult,d.get('save',0))
                continue
            gap,name = max((min(f.dot(x) for f in fs),name) for name,fs in cases.items())
            assert gap>0
            for i,f in enumerate(cases[name]):
                key = name+'#'+str(i)
                assert key not in cur
                todo.append({**cur,key:f})
        if 'save' in extra:
            assert mult==Q(7095,53)
            _,W,Y,_,_,_,K,_,_,Z,_,_=witness
            b0=K+Z
            assert 3*W==2*(K+Y) and 3*(K+Y)<2*(W+Z+Y) and 4*W>3*b0
            assert min(2*(b0-W)+2*(W+Z-Y), K+2*(W+Z-Y))>=b0
        print("A/C:",label,"optimum",val,"nodes/leaves",nodes,leaves,"max -r weight",mult)

    certify("full",old,r,S,Q(659,9521),(22610,53740,66465,0,0,0,25450,0,0,71533,0,9885),{})
    certify("slice",old,r,S,Q(381463,7793201),(0,3208251,4584950,0,0,0,995236,0,0,3208251,1535619,381463),{'slice':j})
    certify("as written",old,-B,n,-Q(1245913,3641466),edge,{'save':-r})
    certify("two-error extension",new,-B,n,-Q(57347611,166029510),
            (0,45480882,65711170,0,0,0,2510153,0,0,54837458,0,0),{'save':-r})


A8 = (8,11,16,13,16,11,8,13)


def raw():
    # Count output fibres directly rather than differentiating the block.
    masses = []
    for p,phases in [(11,(0,2,6)),(13,(0,4))]:
        law = {}
        for s in phases:
            last = (A8*2).index(p,s)
            hist = []
            for t in range(p):
                ys = []
                for x in range(t,p*p,p):
                    for i in range(s,last):
                        x = x*(x+A8[(i+1)%8])*pow(A8[i%8],-1,p*p)%(p*p)
                    y = x*(x+A8[(last+1)%8])%(p*p)
                    if not y%p:
                        ys.append(y//p)
                if ys:
                    assert len(ys)==p and len(set(ys)) in (1,p)
                    hist.append((t, None if len(set(ys))==p else ys[0]))
            law[s] = hist
        assert [(s,t,y) for s in law for t,y in law[s] if y] == (
            [(6,10,7)] if p==11 else [])
        if p==11:
            assert (7,0) in law[2]
        # Affine block map u -> a+b*u. Close the recurrent cycle first.
        def step(s):
            b = sum(y is None for t,y in law[s])
            return Q(len(law[s])-b,p),Q(b,p)
        aa,bb = Q(0),Q(1)
        for s in reversed(phases[-2:]):
            a,b = step(s)
            aa,bb = a+b*aa,b*bb
        m = aa/(1-bb)
        if p==11:
            a,b=step(0)
            m=a+b*m
        masses.append(m)
    # Dyadic even entrants: propagate whole residue balls at decreasing precision.
    # An odd intermediate need not be safe. Continue until a certified trap or failure.
    def pair(x,s,M):
        a,b,c=(A8*2)[s:s+3]
        w=x*(x+b)*pow(a,-1,M)%M
        t=w*(w+c)%M
        if t%b:
            return None
        return t//b,M//b
    aa,bb=Q(0),Q(1)
    for s in (7,5,3,1):
        mod=2**16
        safe=0
        hist=Counter()
        for x in range(mod):
            if x%2:
                out=pair(x,s,mod)
                if out:
                    hist[out[0]]+=1
                continue
            y,m,i=x,mod,s
            while True:
                assert m>=16
                if y%4==2:
                    break
                if not y%16 or (i in (5,7) and not y%8):
                    safe+=1
                    break
                out=pair(y,i,m)
                if out is None:
                    break
                y,m=out
                i=(i+2)%8
        assert len(hist)==mod//A8[(s+1)%8] and set(hist.values())=={4}
        a,b=Q(safe,mod),Q(sum(hist.values()),mod)
        assert a==(Q(3,32) if s<5 else Q(1,8))
        aa,bb=a+b*aa,b*bb
    masses.insert(0,aa/(1-bb)/4)
    assert masses==[Q(11,336),Q(221,1243),Q(4,11)] and prod(masses)==Q(221,104412)
    print("B: cylinder masses",*masses,"product",prod(masses))

    # One composite modulus, no per-prime early exit. A whole return in the
    # invariant lattice certifies the future; unresolved paths are an error.
    lattice = 8*lcm(*A8)
    M = lattice*prod(A8)**3
    hist=Counter()
    for start in range(-100000,100001):
        x,m=start%M,M
        for i in range(24):
            a=A8[i%8]
            t=x*(x+A8[(i+1)%8])%m
            if t%a:
                hist[i//8]+=1
                break
            x,m=t//a,m//a
            if i%8==7 and not x%lattice:
                hist['trap']+=1
                if -11<=start<=0:
                    assert start in (-11,0)
                break
        else:
            raise AssertionError(start)
    assert hist=={0:199161,1:414,2:2,'trap':424}
    print("B: simultaneous lattice test",dict(hist),"escapes",hist['trap']-2)


def trees():
    for p,e,G,arity,depth in [(2,2,lambda x:x*(x-1),2,6),
                              (3,2,lambda x:x*(x+1),2,4),
                              (7,1,lambda x:x**4-2*x**3+x,2,5)]:
        q=p**e
        def ok(x):
            m=q**depth
            for _ in range(depth):
                a=G(x)%m
                if a%q:
                    return False
                x,m=a//q,m//q
            return True
        assert sum(map(ok,range(q**depth)))==arity**depth
    # If s=p=q the triangular map allows every ordinary integer; a singular
    # root of x^2/2 gives a full ball of even integers.
    assert all(x*(x-1)%2==0 and ((2*x)**2//2)%2==0 for x in range(200))
    # Compare moments by actual convolution using both phases of the real tree.
    for p,r,a in ((3,1,1),(5,5,4),(13,33,2)):
        m=p*p
        def moment(support):
            v=Counter({0:1})
            for _ in range(r):
                t=Counter()
                for i,j in product(v,support):
                    t[(i+j)%m]+=v[i]
                v=t
            return Q(m*sum(x*x for x in v.values()),16**r)
        B=moment([0,p,a,a+p])
        assert B<4
        if p==13:
            # Phase zero followed by phase four; test unit inputs before division.
            digits=[]
            for x in range(m):
                z=x
                for i in range(3):
                    z=z*(z+A8[i+1])*pow(A8[i],-1,m)%m
                if z%p and (z+16)%p==0 and z*((z+16)//p)%p in (6,9):
                    digits.append(x)
            assert len(digits)==4 and moment(digits)==B
        print("B: two-digit moment",p,B)


def tails():
    # A raw drop exactly on the rounded boundary.
    assert 10*3-21==9 and 21*3//9==3**2-3+1
    # Height-scale counterexample to replacing little-o by big-O.
    n,L=3,1
    for _ in range(9):
        d=1+Q(1,n*n)
        nxt=n*n-n+1
        assert d.denominator*L==n*n*((n-1)//2)
        assert 1<nxt-(n*n/d-n)<2 and nxt!=n*n/d-n+1+Q(1,nxt*nxt)
        assert Q(1,n-1)-Q(1,n)==Q(1,nxt-1)
        n,L=nxt,lcm(n,L)
    # Direct rational subtraction, not the numerator-state update.
    for seed in range(8,8+136*12,136):
        t=Q(1,seed)
        for a,h in zip([1,1,17,1,1]*2,[1,17,1,1,1]*2):
            assert t.numerator==a
            v,rem=divmod(t.denominator+h,a)
            assert not rem and v%8==1
            t-=Q(1,v)
            assert t.numerator==h
        assert t.denominator%17==8
    # Independent min-weight path vertex covers; vertex L+1 is forbidden.
    for L in range(2,16):
        ans=min(sum(2**(L-i) for i in range(1,L+1) if mask>>(i-1)&1)
                for mask in range(1<<L) if (mask|(mask>>1))==(1<<L)-1)
        assert ans==sum(2**(L-min(i+1,L)) for i in range(1,L+1,2))
    print("C: height boundary, drop, 12 progression seeds and 14 cover minima OK")


def greedy(xs):
    t=Q(0)
    for x in reversed(xs):
        t+=Q(1,x*x)
        assert t<Q(1,(x-1)**2)
    assert all(i<j for i,j in zip(xs,xs[1:]))
    return t


def square():
    # Valuations: incoming v_3=1 despite all three v_3(root)=2.
    xs=[9,36,603]
    t=greedy(xs)
    assert t==Q(2827,215472) and t.denominator%9==3
    def clr(q):
        m=q.denominator
        return next(x for x in range(isqrt(m),m+1) if x*x%m==0)
    # Use prime valuations to avoid scanning the large second denominator.
    def v3(m):
        e=0
        while not m%3:
            e+=1
            m//=3
        return e
    assert v3(clr(t))==1
    assert [(1+v3(greedy(xs[i:]).denominator))//2 for i in range(3)]==[1,2,2]
    # Pure starting value; record a temporary clearance and later return.
    t=Q(1,3)
    xs=[]
    free=[]
    for i in range(1,17):
        x=isqrt(t.denominator//t.numerator)
        x+=int(t*x*x<1)
        assert not xs or x>xs[-1]
        xs.append(x)
        t-=Q(1,x*x)
        assert t>0
        if t.denominator%3:
            free.append(i)
            m=lcm(*xs)
            m//=3**v3(m)
            assert m*m%t.denominator==0 and prod(xs)%(27*m)==0
    assert free==list(range(9,16)) and v3(xs[-1])>0
    # Pell seed #29, repeated prime in first d. Evaluate the original sum,
    # not a polynomial precomputed for the numerator.
    t,u=5,1
    for _ in range(28):
        t,u=51*t+260*u,10*t+51*u
    assert (4*t*t+3)%361==0
    for k in range(1,5):
        z,v=t,u
        ds=[]
        for _ in range(k):
            ds.append(4*z*z+3)
            z,v=z*ds[-1],v*(4*z*z+1)
        assert all(gcd(i,j)==1 for i,j in combinations(ds,2))
        b=z*(4*z*z+3)
        g=2*v*(4*z*z+1)
        xs=[3**(k-1-i)*d for i,d in enumerate(ds)]+[6*z,g,g*b]
        tail=greedy(xs)
        M=6*3**k*b
        P=tail*M**2
        assert P.denominator==1 and gcd(P.numerator,prod(ds)**2)==prod(ds)
        assert (M//19)**2%tail.denominator==0
    print("C/D: repeated 19^2 at R=4..7; (9,36,603); free cuts",free)


def poles():
    # Check g(g(t))-t by exact Taylor coefficients at a flip, including C=B^2.
    def mul(a,b):
        c=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                c[i+j]+=x*y
        return c
    for B,C in product(range(-5,6),range(1,26)):
        g=[0,-1,B,-C]
        g2=mul(g,g)
        h=mul(g2,g)
        h=[-C*x for x in h]
        for i,x in enumerate(g2):
            h[i]+=B*x
        for i,x in enumerate(g):
            h[i]-=x
        assert h[:4]==[0,1,0,2*(C-B*B)]
        if C==B*B:
            assert h[4:6]==[0,4*B**4]
    # Independent quadratic-numerator compatibility obstruction. Clearing
    # denominators gives degree <=12; interpolation at >12 admissible d.
    co=(0,-2,2,2,-4,4,-1,-6,3,2,-3,0,1)
    for d in map(Q,range(2,19)):
        r=d+1/d
        E=d*d-(r-1)*(d+1)
        assert E==-1/d
        V0=(d*d-d+1)**2
        Vd=(E/(d-1/d))**2
        D0=V0*(r+2-2/d)
        Dd=Vd*(2*(2*d-r+1)/E-2/(d-1/d)+r*(1-d*d))
        assert (d*(D0+Dd)-2*(Vd-V0))*(d*d-1)**3==sum(c*d**i for i,c in enumerate(co))
    assert sum(c*2**i for i,c in enumerate(co))==2068
    # Check descent residue exclusions and the model change; count by squares.
    assert {(-i**4+14*i*i*j*j+15*j**4)%16
            for i,j in product(range(16),repeat=2) if gcd(i,j,2)==1}=={7,12,15}
    def rhs(x):
        return x*(x-1)*(x+15)
    for x in range(-5,6):
        assert rhs(4*x-3)==16*(4*(x**3+x*x-5*x+2)+(x+1)**2)
    for p,size in [(7,8),(11,16)]:
        sq=Counter(x*x%p for x in range(p))
        assert 1+sum(sq[rhs(x)%p] for x in range(p))==size
    # Direct rational r scan, bypass v and the elliptic transformation.
    hits=0
    for b in range(1,251):
        for a in range(2*b,12*b+1):
            if gcd(a,b)>1:
                continue
            hits+=1
            assert not all(isqrt(n)**2==n for n in ((a-b)*(a+3*b),a*a-4*b*b))
    print("X: flip jets, Hermite polynomial, descent, rational r tests",hits)


if __name__=='__main__':
    start=monotonic()
    arc()
    certificates()
    raw()
    trees()
    tails()
    square()
    poles()
    print("PASS; elapsed %.3f s"%(monotonic()-start))
