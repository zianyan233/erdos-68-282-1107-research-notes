# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent finite controls for Task 056. No project imports or file I/O."""

from collections import Counter, defaultdict, deque
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import gcd, prod


def ordp(x, p):
    if not x:
        return float("inf")
    k = 0
    while x % p == 0:
        x //= p
        k += 1
    return k


def crt(pairs):
    x, m = 0, 1
    for r, d in pairs:
        x += m * ((r-x) * pow(m, -1, d) % d)
        m *= d
    return x, m


def row(a, b):
    """Direct subtraction, not evaluation of the proposed transfer."""
    assert b > 3*a and b % 2 and gcd(a, b) == 1
    n = b//a
    if n*a < b:
        n += 1
    if n % 2 == 0:
        n += 1
    r = a*n-b
    assert 0 < r < 2*a and n-2 < Fraction(b, a) < n
    f = Fraction(a, b) - Fraction(1, n)
    c, y = f.numerator, f.denominator
    g = r//c
    assert g*c == r == (a-b) % (2*a) and g == gcd(r, b*b)
    assert gcd(a, c) == 1 and (a+c) % 2 and (y*g) % 2
    assert a*g*y == b*(b+r) and y > n*c
    return c, y, g, r


def disk_probes():
    # Include all seven published centers. Generate the tie refinements afresh.
    seeds = [(5,10,93,3), (3,14,183,4), (5,8,37,3), (3,8,39,3),
             (3,8,29,3), (3,8,29,1), (3,8,249,2)]
    for a in range(2, 19):
        for b in range(3*a+1, 3*a+80):
            if b % 2 and gcd(a,b) == 1:
                for p in (3,5,7):
                    seeds.extend((p,a,b,h) for h in (1,2,3,4))
    seen, count, deleted = set(), 0, Counter()
    for p,a,b,h in seeds:
        c,y,g,r = row(a,b)
        E,N,W,q = (ordp(x,p) for x in (b,b+r,2*b+r,a))
        if h <= E or h <= N:
            x = 0 if h <= E else -r
            assert (x-b) % p**h == 0 and (x+r) % p**q == 0
            assert ordp(r,p) <= 2*ordp(x,p)
            deleted["zero" if not x else "root"] += 1
            continue
        assert h > q and ordp(g,p) == min(ordp(r,p),2*E)
        t = h-E
        loss = max(0,N-E)
        assert loss >= q
        if p==3 and ordp(r,p)==E:
            assert (W>E) != (N>E)
        seen.add(("loss" if N>E else "low" if N<E else "flat" if W==E
                  else "tie" if W>=h else "gain", p))
        H = h + int(W >= h)
        centers = [b] if H == h else [b+j*p**h for j in range(p)
                                       if (2*(b+j*p**h)+r) % p**H]
        assert len(centers) == (1 if H == h else p-1)
        for z in centers:
            # Measure depth on actual rational images, stripping the unit divisor.
            D = a*g
            den = p**ordp(D,p)
            values = []
            for u in range(p*p):
                x = z+p**H*u
                v, rem = divmod(x*(x+r), den)
                assert not rem
                values.append(v)
            depth = min(ordp(v-values[0],p) for v in values)
            order = ordp(values[0],p)
            assert order == ordp(y,p) == E+N-ordp(D,p)
            assert depth == H+min(W,h)-ordp(D,p)
            assert len({v % p**(depth+2) for v in values}) == p*p
            new = depth-order
            assert new == (t+W-N if W<h else 2*t+1)
            assert 0 < new and new+1 <= (1+int(W>E))*(t+1)-loss
            count += 1
    assert {k for k,p in seen} == {"loss","low","flat","tie","gain"}
    assert ("flat",3) in seen and len(deleted) == 2
    # Discount by the PRE-row count. Abstract sequences check all interleavings.
    for actions in product(range(3), repeat=7):
        T, C, paid = 4, 0, Fraction(0)
        for op in actions:
            cost = int(op==0)
            if T-cost < 2:
                break
            paid += Fraction(cost,2**C)
            C += int(op==2)
            T = (2 if op==2 else 1)*T-cost
            assert paid + Fraction(T,2**C) == 4
    # Fixed class 7 mod 30, external zero approximants. Gap 13 is absorbed.
    for size in (1,2,4):
        ps = [13,7,11,17][:size]
        b,m = crt([(37,60)]+[(0,p**2) for p in ps])
        for x in (b,b+m):
            a = 10
            assert x % 30 == 7
            c,y,g,r = row(a,x)
            assert (r,g,c) == (13,13,1) and all(y%p == 0 for p in ps)
    print("disk images",count,"deletions",dict(deleted),"discount and CRT OK")


def dyadic_descent():
    rank = {(2,3):4,(4,3):1,(4,5):2,(4,7):5,(8,3):3,(8,5):5,(8,7):5}
    edges = set()
    for (a,m),level in rank.items():
        for gap in range(2,2*m,2):
            C = gap & -gap
            v = gap//C
            if gcd(gap,m)>1 or not any((a*n*n+gap)%m==0 for n in range(m)):
                continue
            d = min(8,2*C)
            # Directly run every odd intermediate residue, no formula for d_*.
            gaps = {(C-y*(y+gap)*pow(m*v,-1,d))%d for y in range(1,d,2)}
            assert len(gaps) == 1
            nxt = gaps.pop()
            assert (C-nxt)*m*v % d == (1+gap)%d
            assert (nxt == 1 or rank[C,nxt] < level)
            if a<=4:
                assert C<=4
            edges.add((a,m,C,v,nxt))
    assert len(edges)==13
    # Check entire small images modulo another 5 digits, including depth 1.
    for gap in range(4,41,4):
        for j in range(1,7):
            depth = max(3,j+1)
            for y in range(1,2**j,2):
                vals = [(y+i*2**j)*(y+i*2**j+gap) for i in range(64)]
                assert len({v % 2**depth for v in vals}) == 1
                assert len({v % 2**(depth+5) for v in vals}) == 32
    for q in range(1,6):
        for h in range(1,9):
            H = max(h,q+1)
            for gap in range(1,2**(q+1),2):
                b = 2**q-gap
                vals = [x*(x+gap)//2**q for x in (b+i*2**H for i in range(32))]
                assert len({v % 2**(H-q+5) for v in vals})==32
                assert len({v % 2**(H-q) for v in vals})==1
    print("dyadic rank edges",len(edges),"full-image samples OK")


def corridor_tests():
    def value(x):
        y = x*x+x
        return (y*y+y)**2
    roots = [i for i in range(29) if (value(i)+1)%29==0]
    assert roots == [9,19]
    assert all(sum((value(i+29*j)+1)%841 == 0 for j in range(29))==1
               for i in roots)
    early = value(Fraction(-1,2))
    late = (Fraction(-1,2)**2-Fraction(1,2))**2
    assert (early,late)==(Fraction(9,256),Fraction(1,16))
    assert ((early+1).numerator,(late+1).numerator)==(5*53,17)
    # Completed intervals, including a sharp three-digit case. Each list ends just before re-entry.
    for a,b,fees,budget in [(6,655,[1,1,1,9,1],0), (18,347,[1,3,9],1),
                            (213,1561,[1,1,1,1,9,81],2)]:
        hits = []
        for i,fee in enumerate(fees):
            assert (a%3==0) == (i==0)
            c,y,g,r = row(a,b)
            assert g == fee
            if ordp(2*b+r,3)>ordp(b,3)>0:
                hits.append(ordp(g,3))
            a,b=c,y
        assert a%3==0 and hits == ([budget] if budget else [])
        assert ordp(prod(fees),3) == (2,3,6)[budget]
    for a,b,e in [(11,477,2),(29,3861,3)]:
        c,y,g,r = row(a,b)
        assert ordp(2*b+r,3)>e==ordp(b,3)==ordp(y,3)==ordp(g,3)
    # Simultaneous nonunit hits, with the same three rows for both primes.
    a,b = 12765,126727399579033
    scale = Fraction(1)
    fees = 1
    for i,goal in enumerate([(25442,1),(3389,15),(30,225)]):
        c,y,g,r = row(a,b)
        assert (c,g)==goal
        for p in (3,5):
            assert (a%p==0)==(i==0)
            assert (ordp(2*b+r,p)>ordp(b,p)>0)==(i==1)
        scale *= Fraction(r,a)
        fees *= g
        a,b=c,y
    assert fees==3**3*5**3 and scale==Fraction(a*fees,12765)<2**3
    print("simple roots",roots,"exceptions 5,17,53; paid 3-adic corridors OK")


def pair_tests():
    # The rightmost endpoint in (3) cannot include a terminal head.
    assert row(3,11)==(4,55,1,4) and row(4,55)==(1,165,5,5)
    # Retain the whole modulus 2A, not just its dyadic gcd.
    for A in range(2,50,2):
        d = gcd(2*A,8)
        for m,l,u,v in product(range(1,8,2), repeat=4):
            for label in range(1,2*A,2):
                y = A-v*l
                if (u*y - m*label**2 + u*A*label) % (2*A):
                    continue
                P = u*v
                assert (P*l+m)%d==0
                if (m-l)%4==0:
                    assert P%4==3
                if m==l and (A%4==0 or A%3==0):
                    if A%3==0 and (v%3==0 or ordp(u,3)%2):
                        continue
                    assert P>=7
    for m,b,expected in [(13,619,(18,5,1,7)),(13,47,(18,7,1,5)),
                         (29,381,(6,7,9,1))]:
        A,y,u,_ = row(m,b)
        l,_,v,_ = row(A,y)
        assert (A,l,u,v)==expected
    found = set()
    for m in range(3,72,2):
        for b in range(3*m+2,3*m+902,2):
            if gcd(m,b)>1:
                continue
            A,y,u,_=row(m,b)
            l,_,v,_=row(A,y)
            P=u*v
            assert P*l < 4*m and (P*l+m)%gcd(8,2*A)==0
            assert (P*l+m*((y*u)//b)**2)%(2*A)==0
            if A%3==0:
                assert v%3 and ordp(u,3)==2*ordp(b,3)
                assert ((P*l+m)%3==0) == (u%3!=0)
            if (m-l)%4==0:
                assert P%4==3
                if (m-l)%8==0 and (A%4==0 or A%3==0):
                    assert P>=7
            found.add(P)
    assert {1,3,5,7,9}<=found
    for k in range(1,65):
        for R in range(k//2+1):
            assert (7**(k-R)*3**R)**2 >= 21**k > 16**k
    W = [(1,3,1),(3,5,5),(1,2,2),(1,1,1),(1,6,2),(3,7,1),(7,37,37)]
    assert prod(Fraction(r,a) for a,r,g in W)==prod(g for a,r,g in W)==740
    assert sum(a==1 for a,r,g in W)==4 and all(a%37 for a,r,g in W)
    print("pair floors, density, seven-row comparison OK")


def peel(arcs):
    """Two directed Kahn passes. Return IDs allowing infinite futures, then both."""
    rev = [set() for _ in arcs]
    for i,ns in enumerate(arcs):
        for j in ns:
            rev[j].add(i)
    active = set(range(len(arcs)))
    for forward,back in [(arcs,rev),(rev,arcs)]:
        degree = {i:len(forward[i]&active) for i in active}
        work = deque(i for i in active if not degree[i])
        while work:
            i = work.popleft()
            active.remove(i)
            for j in back[i]&active:
                degree[j] -= 1
                if not degree[j]:
                    work.append(j)
        if forward is arcs:
            future = active.copy()
    return future,active


@lru_cache(None)
def odd_squares(d):
    return {i*i%d for i in range(1,2*d,2)}


def mixed(heads,expected):
    primes = tuple(a//2 for a in heads)
    D = prod(primes)
    units = [i for i in range(D) if gcd(i,D)==1]
    routes, states = set(),set()
    # Enumerate raw gaps first. Test existence of the first odd label directly.
    for a in heads:
        for r in range(1,2*a,2):
            if gcd(a,r)>1:
                continue
            for m in range(3,r+1,2):
                if r%m:
                    continue
                u=r//m
                for s in range(2,2*m,2):
                    if gcd(s,m)>1:
                        continue
                    for b in heads:
                        if s%b or (a,b)==(34,34):
                            continue
                        v = s//b
                        assert u*v<7
                        if gcd(u,m)*gcd(v,b)>1:
                            continue
                        if (-u*s*pow(a,-1,m))%m not in odd_squares(m):
                            continue
                        edge=(a,u,m,v,b)
                        routes.add(edge)
                        assert gcd(m*u*v,D)==1
                        # Solve the two implicit equations over one CRT ring.
                        before = defaultdict(list)
                        for z in units:
                            before[z*(z+r)%D].append(z)
                        for y in units:
                            t=y*(y+s)*pow(m*v,-1,D)%D
                            if gcd(t,D)>1:
                                continue
                            for z in before[a*u*y%D]:
                                mark=gcd(D,(2*z+r)*(2*y+s))
                                states.add((edge,z,t,mark))
    states=sorted(states)
    # Test the unsimplified consecutive-label condition modulo 2B.
    after=defaultdict(set)
    for e in routes:
        a,u,m,v,b=e
        for f in routes:
            c,w,n,_,_=f
            if b==c and (-v*w*n*pow(m,-1,2*b))%(2*b) in odd_squares(2*b):
                after[e].add(f)
    endings=defaultdict(list)
    for i,(e,z,t,_) in enumerate(states):
        endings[e,t].append(i)
    arcs=[set() for _ in states]
    for j,(f,z,_,_) in enumerate(states):
        for e in routes:
            if f in after[e]:
                for i in endings[e,z]:
                    arcs[i].add(j)
    _,live=peel(arcs)
    proj={states[i][0] for i in live}
    counts=tuple(sum(states[i][3]%p==0 for i in live) for p in primes)
    audit=(len(routes),len(states),len(live),len(proj),counts)
    print(heads,audit,"raw arcs",sum(map(len,arcs)))
    assert audit==expected
    if heads==(34,38):
        assert {(a,b) for a,u,m,v,b in routes}=={(34,38),(38,34),(38,38)}
        assert any(e[0]==34 for e in proj)
    if heads==(14,22):
        assert sorted(proj)==[(14,1,25,1,14),(14,1,27,1,22),(22,1,17,1,22),
                              (22,1,27,1,14),(22,1,31,1,14),(22,1,41,1,22)]
        print("unit-fee projections",[(a,m,b) for a,u,m,v,b in sorted(proj)])
        remove={i for i,(e,*_) in enumerate(states) if e[2]==25}
        assert {states[j][0] for i in live&remove for j in arcs[i]&live}=={
            (14,1,27,1,22)}
        assert not peel([set() if i in remove else ns-remove
                         for i,ns in enumerate(arcs)])[0]
        mod3=[(z,y,t) for z,y,t in product(range(3),repeat=3)
              if (14*y-z*(z+25))%3==0 and (25*t-y*(y+14))%3==0]
        assert mod3==[(0,0,0),(1,1,0),(2,0,0)]
        print("25 removed: no infinite future; (z,y,t) mod 3",mod3)


@lru_cache(None)
def next_mask(p,k,a,r,c,mask):
    # R8-G §5 cap-16 cross-check. Lift individual inputs before division.
    g = r//c
    d = a*g
    q = p**ordp(d,p)
    mod = p**k
    label_test = p**ordp(2*a,p)
    out = set()
    for x in mask:
        if gcd(x,p)>1 and (2*a)%p==0:
            continue
        for b in range(x,mod*q,mod):
            if (b+r-a)%label_test:
                continue
            w,rem=divmod(b*(b+r),q)
            if rem or (w%p==0 and (2*c)%p==0):
                continue
            out.add(w*pow(d//q,-1,mod)%mod)
    return frozenset(out)


WORD = (8,11,16,13,16,11,8,13)


def cap16():
    spec=((2,6),(3,4),(5,2),(7,2),(11,1),(13,1))
    initial=tuple(frozenset(range(p**k)) for p,k in spec)
    vertices=[(a,initial) for a in range(1,17,2)]
    ids={s:i for i,s in enumerate(vertices)}
    moves=[]
    for a,masks in vertices:
        successors=set()
        for r in range(1,2*a):
            if gcd(r,a)>1:
                continue
            for g in range(1,r+1,2):
                if r%g or not 1<=r//g<=16:
                    continue
                c=r//g
                new=[]
                for (p,k),mask in zip(spec,masks):
                    nxt=next_mask(p,k,a,r,c,mask)
                    if not nxt:
                        break
                    new.append(nxt)
                else:
                    state=c,tuple(new)
                    if state not in ids:
                        ids[state]=len(vertices)
                        vertices.append(state)
                    successors.add((ids[state],g))
        moves.append(successors)
    arcs=[{j for j,g in step} for step in moves]
    future,live=peel(arcs)
    stats=len(vertices),sum(map(len,moves)),len(future),len(live)
    print("archived cap 16",stats)
    assert stats==(2378,2635,299,112)
    paths={(i,()) for i in live}
    for _ in range(9):
        paths={(j,path+(vertices[i][0],)) for i,path in paths for j,g in moves[i]
               if j in live and g==1}
    assert all(g==1 for i in live for j,g in moves[i] if j in live)
    assert {path for _,path in paths}=={(WORD*2)[i:i+9] for i in range(8)}


def local(x,p,i,steps,precision):
    """Evaluate on an integer representative, retaining precision digits at exit."""
    heads=[WORD[j%8] for j in range(i,i+steps+1)]
    mod=p**precision
    for a in heads[:-1]:
        mod *= p**ordp(a,p)
    simple=True
    for a,r in zip(heads,heads[1:]):
        if (x+r-a)%p**ordp(2*a,p) or (x%p==0 and 2*a*r%p==0):
            return None
        if p>2 and (2*x+r)%p==0:
            simple=False
        cost=p**ordp(a,p)
        mod //= cost
        x=(x*(x+r)//cost)*pow(a//cost,-1,mod)%mod
    return x%mod,simple


def branch_data(p,i):
    if p==2:
        return 2,ordp(WORD[(i+1)%8],2)
    return 4,1


def list_branches(p,i):
    n,h=branch_data(p,i)
    return tuple(x for x in range(p**h) if local(x,p,i,n,1) is not None
                 and local(x,p,i,n,1)[1])


def inverse_prefix(p,syms):
    # Rotate the auxiliary primes back to their natural cut just before phase 0.
    start={2:-1,11:-2,13:0}[p]
    length=branch_data(p,start)[0]
    x,k=(1,1) if p==2 else (0,0)
    for i in reversed(range(start,4*len(syms),length)):
        n,h=branch_data(p,i)
        z = syms[i//4] if p==13 else list_branches(p,i)[0]
        for depth in range(2 if p==2 else 1,k+1):
            options=[z+j*p**h for j in range(p)]
            fits=[w for w in options if local(w,p,i,n,depth)==(x%p**depth,True)]
            assert len(fits)==1
            z=fits[0]
            h+=1
        x,k=z,h
    return local(x,p,start,-start,k)[0],p**k


def exact_lap(b):
    b0=b
    sq=b*b
    individual=[]
    for a,r in zip(WORD,WORD[1:]+WORD[:1]):
        c,y,g,gap=row(a,b)
        assert c==gap==r and g==1 and b<y<b*b
        assert y%b0==0 and gcd(a,b0)==1
        mul=r*pow(a,-1,sq)%sq
        assert mul!=1 and (y-b*mul)%sq==0
        individual.append(mul)
        b=y
    assert prod(individual)%sq==1 and (b-b0)%sq==0 and b-b0<b0**256
    return b


def itinerary_tests():
    for p,phases in [(13,{0:(4,11),4:(6,9)}),(11,{2:(4,5),6:(1,3,6,8)}),
                     (2,{1:(7,9),3:(7,9),5:(1,7),7:(1,7)})]:
        for i,expected in phases.items():
            assert list_branches(p,i)==expected
            n,h=branch_data(p,i)
            if p==13:
                assert all(local(x,p,i,n,1) is None or x in expected for x in range(p))
            for z in expected:
                outputs={local(z+j*p**h,p,i,n,2)[0] for j in range(p**2)}
                assert outputs==(set(range(1,4,2)) if p==2 else set(range(p*p)))
        print(p,"simple branches",phases)
    b=24292165005
    last=exact_lap(b)
    assert (b%13,last%13,last.bit_length())==(4,11,7984)
    print("control",b,last.bit_length(),"bits; L=0")
    matches=Counter()
    for bits in product(range(2),repeat=5):
        symbols=[((4,11),(6,9))[i%2][j] for i,j in enumerate(bits)]
        cells=[inverse_prefix(p,symbols) for p in (2,11,13)]
        b,m=crt(cells)
        b+=m
        assert b>24 and all(b%d==x for x,d in cells)
        # Check all 20 rows forward at every relevant place, independently of
        # the inverse choices. The first eight are also evaluated over Q.
        for p in (2,11,13):
            assert local(b,p,0,20,1) is not None
        assert [local(b,13,0,4*i,1)[0] for i in range(5)]==symbols
        last=exact_lap(b)
        diff=last-b
        L=next((i for i in range(3) if symbols[i]!=symbols[i+2]),3)
        if L<3:
            assert ordp(diff,13)==L
        assert diff%(b*b*13**L)==0
        matches[L]+=1
        if bits==(0,0,1,0,0):
            print("first five marker symbols",symbols,"ordinary CRT start",b)
    assert matches=={0:16,1:8,2:4,3:4}
    assert 16**(2+3)+2+4==1048582
    print("same-phase L=0,1,2,>=3",tuple(matches[i] for i in range(4)))


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    disk_probes()
    dyadic_descent()
    corridor_tests()
    pair_tests()
    mixed((34,38),(31,4076,258,16,(31,0)))
    mixed((14,),(3,9,0,0,(0,)))
    mixed((22,),(9,45,0,0,(0,)))
    mixed((14,22),(29,683,25,6,(8,1)))
    cap16()
    itinerary_tests()
    print("R9-RT-O finite checks PASS")
