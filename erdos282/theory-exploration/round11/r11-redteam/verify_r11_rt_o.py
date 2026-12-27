# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent finite falsification controls. No imports from the project; no file I/O."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, gcd, isqrt, lcm, prod

if not __debug__:
    raise RuntimeError("assertions required")

WORD = (8, 11, 16, 13, 16, 11, 8, 13)
SEED = 24292165005
S = (2, 11, 13)


def v(n, p):
    assert n != 0
    if isinstance(n, Q):
        return v(n.numerator, p) - v(n.denominator, p)
    k = 0
    while not n % p:
        k += 1
        n //= p
    return k


def step(j, word=WORD):
    return word[j % len(word)], word[(j+1) % len(word)]


def prefix(a, b, length):
    """Pick the gap directly in its parity class. Reduce using the full product."""
    out = []
    for _ in range(length):
        if a == 1:
            break
        assert b > 3*a and b % 2 and gcd(a, b) == 1
        r = (a-b) % (2*a)
        n, rem = divmod(b+r, a)
        assert not rem and n % 2 and a*(n-2) < b < a*n
        g = gcd(r, b*n)
        y = b*n//g
        assert g == gcd(r, b*b) and g % 2 and gcd(y, r//g) == 1
        assert y > n*(r//g) and y % 2
        out.append((a, b, r, n, g, b+a*n, y))
        a, b = r//g, y
    return out


def screen(rows, width, record):
    # Accumulate collisions before taking the lcm. Keep the sign in -u/V.
    blocks = [2*rows[0][1]]
    for j, (a, _, r, _, g, D, _) in enumerate(rows):
        blocks.append(a*r*g)
        u, V = r*r, 4*a*g
        for t in range(j+1, len(rows)):
            A, b, R, n, fee, E, y = rows[t]
            z = b*V+u
            assert not z % D**2 and (t != j+1 or z == D**2)
            assert u % gcd(b, D*D) == 0
            defect = V*R-2*u
            # Test a stronger label divisibility before multiplying by the fee.
            assert defect and not defect % gcd(E, D**2)
            assert not (V*R-u) % gcd(n, D**2)
            new_u = u*(V*R-u)
            new_V = V**2*A*fee
            assert new_u and not new_u % gcd(y, D**2)
            assert new_V*y+new_u == z*(V*(b+R)-u)
            assert fee*new_u % gcd(n, D**2) == 0
            if t-j <= width:
                blocks.extend((defect, fee*new_u))
            u, V = new_u, new_V
    M = lcm(*blocks)
    live = 0
    for i, row in enumerate(rows):
        D = row[5]
        cutoff = gcd(D, M)
        M = lcm(M, D)
        if cutoff == D:
            continue
        live += 1
        def mass(value):
            h = gcd(value, D)
            return h // gcd(h, cutoff)
        assert all(mass(t[1])*mass(t[3]) == 1 for t in rows[:i+1])
        assert all(mass(t[5]) == 1 for t in rows[:i])
        if gcd(D//cutoff, cutoff) > 1:
            record['split base'] += 1
        if D//cutoff % 2 == 0:
            record['high two'] += 1
        locked, windows = 1, []
        for k in range(i, len(rows)):
            _, b, _, n, _, E, y = rows[k]
            label, hit = mass(n), mass(E)
            assert mass(b) == locked and gcd(label*hit, locked) == gcd(label, hit) == 1
            locked *= label
            assert mass(y) == locked
            if label > 1:
                record['lock'] += 1
            if k > i and hit > 1:
                record['echo'] += 1
            windows.append(label*hit)
            tail = windows[-width-1:]
            assert lcm(*tail) == prod(tail) and (D//cutoff) % prod(tail) == 0
    return live


def packing():
    cases = [(a,b) for b in range(1,112,2) for a in range(2,24)
             if b > 3*a and gcd(a,b) == 1]
    cases.extend([(40,229),(26,3677),(5,139),(9,67),(572,6310610131)])
    assert [x for x,n in Counter(cases).items() if n > 1] == [(9,67)]
    evidence = Counter()
    def counts(x):
        rows = prefix(*x,8)
        return (1,len(rows),sum(t[4]!=1 for t in rows),screen(rows,2,evidence))
    data = {x:counts(x) for x in set(cases)}
    total = tuple(map(sum, zip(*(data[x] for x in cases))))
    unique = tuple(map(sum, zip(*data.values())))
    assert total == (682,2187,611,1954)
    assert [x[2:5:2] for x in prefix(3,11,4)] == [(4,1),(5,5)]
    for s in range(17,670,2):
        for a in (3,4,7,8,13,29):
            if 3*a < s and gcd(a,s)==1:
                screen(prefix(a,s,7),1,evidence)
    # Force large 2-order: 3n-1 = 2^17, r=2, first D=2^18.
    special = prefix(3,2**17-1,3)
    assert special[0][5] == 2**18
    screen(special,1,evidence)
    assert all(evidence[k] for k in ('lock','echo','split base','high two'))
    for G in (1,2,3,9):
        for N in (1,2,4,16,81,256,1024,2**50):
            L = 0
            while (2*G)**(2*(L+1)) <= N:
                L += 1
            assert (2*G)**(2*L) <= N < (2*G)**(2*L+2)
            assert sum(G**(d+1)*2**d for d in range(1,L+1)) <= 2*G*isqrt(N)
    print("packing: with repetitions",total,"distinct",unique,"edge observations",sorted(evidence.items()))


def charts():
    # Evaluate rational block maps over Q first, then reduce; test actual images.
    def image(x,j,k):
        z = Q(x)
        deriv = Q(1)
        for t in range(j,j+k):
            a,r = step(t)
            deriv *= (2*z+r)/a
            z *= (z+r)/a
        return z,deriv
    for p,j,good,bad in [(11,0,{9},set()),(11,2,{4,5},set()),(11,6,{1,3,6,8},{10}),
                         (13,0,{4,11},set()),(13,4,{6,9},set())]:
        k = 2 if j == 0 and p == 11 else 4
        # The 11 entry 9 is sufficient, not asserted exhaustive.
        passed, singular = set(),set()
        for x in range(1,p):
            z = Q(x)
            for t in range(j,j+k-1):
                a,r = step(t)
                z *= (z+r)/a
                if z.numerator % p == 0:
                    break
            else:
                val,d = image(x,j,k)
                if val.denominator % p:
                    (passed if v(d,p)==-1 else singular).add(x)
        if k==4:
            assert (passed,singular)==(good,bad)
        else:
            assert good <= passed and (image(9,0,1)[0]-6).numerator % 11 == 0
        for x in good | bad:
            vals = set()
            for t in range(p*p):
                z,d = image(x+t*p,j,k)
                assert z.denominator % p
                vals.add(z.numerator*pow(z.denominator,-1,p*p) % (p*p))
            assert (len(vals)==p*p) == (x in good)
    for j in (0,1,3,5,7):
        k = 1 if not j else 2
        mod = 16 if not j else step(j)[1]
        roots = set()
        for x in range(1,mod,2):
            z,d = image(x,j,k)
            if v(z,2) != 0:
                continue
            roots.add(x)
            assert v(d,2) == 2-mod.bit_length()
            lifts = [image(x+mod*t,j,k)[0] for t in range(64)]
            assert {z.numerator*pow(z.denominator,-1,128)%128 for z in lifts} == set(range(1,128,2))
        assert roots == ({13} if not j else {1,7} if mod==8 else {7,9})
    assert all(gcd(a,r)==1 and 0<r<2*a and (a+r)%2 for a,r in map(step,range(8)))
    print("O charts: direct disk images, singular 10 and odds checked")


def compatibility():
    # Replay a cylinder obtained from three separate local branch constraints.
    for choices in ((7,7,1,4,1,4,6),(9,9,7,5,8,11,9)):
        constraints = {2:{0:13,1:choices[0],3:choices[1],5:choices[2]},
                       11:{0:9,2:choices[3],6:choices[4]},
                       13:{0:choices[5],4:choices[6]}}
        residue,mod = 0,1
        for p in S:
            power = p**(15 if p==2 else 3)
            def valid(x):
                precision = power
                for j in range(8):
                    a,r = step(j)
                    if j in constraints[p]:
                        disk = p if p!=2 else 16 if not j else r
                        if precision%disk or x%disk!=constraints[p][j]:
                            return False
                    div = gcd(a,precision)
                    if (x+r)%div:
                        return False
                    precision //= div
                    label = (x+r)//div*pow(a//div,-1,precision)%precision
                    if label%p==0:
                        return False
                    x = x*label%precision
                return True
            z = next(x for x in range(1,power) if valid(x))
            residue += mod*((z-residue)*pow(mod,-1,power)%power)
            mod *= power
        for b in (residue+mod,residue+3*mod):
            rows = prefix(8,b,8)
            assert len(rows)==8
            for j,(a,x,r,n,g,D,_) in enumerate(rows):
                assert (a,r)==step(j) and g==1 and gcd(n*D,143)==1
                for p in S:
                    if j in constraints[p]:
                        disk = p if p!=2 else 16 if not j else r
                        assert x%disk==constraints[p][j]
    # Late mergers for the signed climb. Invert the previous rows digit by digit.
    for q in (3,5,7,11,17):
        y = -(q+1)
        for a in range(q,1,-1):
            x = -1
            for k in range(1,5):
                x = next(x+t*q**k for t in range(q)
                         if ((x+t*q**k)*(x+t*q**k+a+1)-a*y)%q**(k+1)==0)
            y = x
        assert (y+1)%q==0 and (y+1)%q**3!=0
        assert -(q+1)*(-(q+1)+(q+2))==-(q+1)
    print("CRT: two independent 8-row cylinders; signed climb late mergers")


def strip(x):
    # Works only when the denominator is entirely supported on S.
    a,b = x.numerator,x.denominator
    for p in S:
        while not a%p:
            a //= p
        while not b%p:
            b //= p
    assert b==1
    return a


def seed():
    ordinary = prefix(8,SEED,16)
    assert len(ordinary)==16
    for j,(a,b,r,n,g,D,y) in enumerate(ordinary):
        assert step(j)==(a,r) and g==1
        assert strip(b)==b and strip(D)*(1 if a%2==0 else 2)==D
        if j<15:
            assert strip(n)==n
        else:
            assert strip(n)*11==n and n%121==110 and gcd(n,26)==1
            assert strip(n)*a!=strip(b)+r and strip(y)==strip(b)*strip(n)
            assert y.bit_length()==2043003 and v(y,11)==1
            # Continuing the specified gap would now incur an 11 fee if integral.
            assert gcd(y*y,step(16)[1])==11
    assert ordinary[7][-1].bit_length()==7984
    assert ordinary[0][5]==48584330021==149*8941*36469
    assert screen(ordinary[:8],2,Counter())
    print("seed: b,n,D through 14; n15 mod 121 = 110; cut 16 bits",y.bit_length(),"v11",v(y,11))


def graph(p, word=WORD, start=SEED):
    """Floyd on the non-truncated graph, including the absorbing phase loop."""
    size = len(word)
    def move(state):
        j,x = state
        a,r = step(j,word)
        return ((j+1)%size, x*(x+r)*pow(a,-1,p)%p)
    root = (0,start%p)
    lo,hi = move(root),move(move(root))
    while lo!=hi:
        lo,hi = move(lo),move(move(hi))
    mu = 0
    lo = root
    while lo!=hi:
        lo,hi = move(lo),move(hi)
        mu += 1
    period = 1
    hi = move(lo)
    while lo!=hi:
        hi = move(hi)
        period += 1
    assert period%size==0 and mu+period<=size*p
    states = []
    hits = []
    labels = []
    x = start%(p*p)
    multiplier = 1
    for j in range(mu+period):
        a,r = step(j,word)
        states.append((j%size,x%p))
        if not (x+r)%p:
            labels.append(j)
        if not (2*x+r)%p:
            if not hits:
                assert v(2*x+r,p)==1
            hits.append(j)
        if j>=mu:
            multiplier = multiplier*(2*x+r)*pow(a,-1,p)%p
        x = x*(x+r)*pow(a,-1,p*p)%(p*p)
    assert len(set(states))==len(states) and states[mu]==(mu%size,x%p)
    if lo[1]==0:
        assert period==size and labels==[mu-1]
        assert all(x==0 for _,x in states[mu:])
        return hits,mu,0,None
    assert not labels
    reflected = {(j,(-step(j,word)[1]-x)%p) for j,x in states}
    assert all(x for _,x in reflected)
    assert len(set(states)&reflected)<=len(hits)+2
    assert len(hits)<=size and 2*len(states)-len(hits)-2<=size*(p-1)
    return hits,mu,period,multiplier


def walk(word,x,first,count,m):
    # Direct row iteration, no jet, no interpolation or derivative approximation.
    maps = [(step(j,word)[1],pow(step(j,word)[0],-1,m)) for j in range(first,first+len(word))]
    full,rest = divmod(count,len(word))
    for _ in range(full):
        for r,inv in maps:
            x = (x*(x+r)*inv)%m
    for r,inv in maps[:rest]:
        x = (x*(x+r)*inv)%m
    return x


def traces():
    # Published values as targets only; derive the first return and order.
    expected = {
        19: ([5],2,8,0,None), 149: ([0,30],33,16,138,148),
        197: ([7],14,16,84,28), 5851: ([6],5,280,0,None),
        8941: ([0],17,256,3367,8940), 13921: ([2],122,0,None,None),
        36469: ([0],257,624,16291,9117)}
    lags = []
    for p in sorted(expected):
        assert all(p%i for i in range(2,isqrt(p)+1)) and gcd(p,286)==1
        hits,mu,L,c = graph(p)
        d = None
        if c:
            assert max(hits)<mu
            d = next(k for k in range(1,p) if pow(c,k,p)==1)
            assert (p-1)%d==0
            m = p**4
            x = walk(WORD,SEED,0,mu,m)
            assert v(walk(WORD,x,mu,L,m)-x,p)==1
            assert v(walk(WORD,x,mu,L*d,m)-x,p)==2
            if p==197:
                assert v(walk(WORD,x,mu,L*d*p,m)-x,p)==3
            if len(hits)==1:
                lags.append(L*d*p)
        elif L:
            assert hits[0]>=mu
        obs = (hits,mu,L,c,d)
        assert obs==expected[p]
        print("trace",p,obs)
    common = lcm(*lags)
    assert common==121968310254178093655040 and common%prod((8941,36469,197))==0
    assert common<prod(lags)
    print("least common cube lag by (8)",common)


def lifting():
    # The generic 3-adic obstruction is NOT a dormant trajectory at 3.
    assert [sum(t*t for t in range(p))%p for p in (3,5)]==[2,0]
    for r in (1,2):
        assert all((x+r)%3==0 or (2*x+r)%3==0 for x in (1,2))
    x = 0
    for _ in range(3):
        x += 3+x*x
    assert x==243 and v(x,3)!=2
    for p,e in ((3,2),(5,1),(5,2),(7,1)):
        m = p**(e+4)
        x = 0
        for k in range(1,2*p**3+1):
            x = (p**e + (1+p)*x + x*x + x**3)%m
            assert v(x,p)==e+v(k,p)
    # Local row example, not asserted to admit all simultaneous active choices.
    w = (16,11,12,11,16,17,16,17)
    assert graph(5,w,2)==([0],2,8,1)
    M = 5**6
    x = walk(w,2,0,2,M)
    for k in (1,2,5,10,25,125):
        assert v(walk(w,x,2,8*k,M)-x,5)==1+v(k,5)
    # Repeat the phase clock fivefold: now 5 divides ell, not d.
    assert graph(5,w*5,2)==([0],2,40,1)
    for k in (1,2,5,25):
        assert v(walk(w*5,x,2,40*k,M)-x,5)==2+v(k,5)
    print("lift: Q^3(0)=243 at 3; local 5: (ell,d,e)=(8,1,1),(40,1,2)")


def anchors():
    F = 1
    close = spikes = 0
    for n in range(1,101):
        F = lcm(F,n)
        half = lcm(*range(1,(n+1)//2+1))
        assert not comb(n,n//2) % (F//half) and F<=4**n
        if n not in (8,12,16):
            continue
        M = F*F << (3*n)
        assert M<=1<<(7*n)
        J = {a*b<<k for a,b,k in product(range(1,n+1),range(1,n+1),range(n+1))}
        assert all(M%j==0 and M//j*n*n>=4**n for j in J)
        samples = [SEED,M-1,0,1,M//2-1,M//2,M//2+1]+[i*M//173 for i in range(173)]
        for t in samples:
            if max(j*t%M for j in J)*2*n >= (2*n-5)*M:
                spikes += 1
            else:
                close += 1
                assert min(q*t%M for q in range(1,n+1))*(n<<n)<M
        for y in (Q(1,n<<n),Q(1,2*n),Q(1,n)-Q(1,M)):
            k = next(h for h in range(n+1) if (1<<h)*y*n>=1)
            z = (1<<k)*y
            b = (z.denominator-1)//z.numerator
            assert 1<=b<=n and 1-Q(2,n)<=b*z<1
    assert (close,spikes)==(17,523)
    # A non-diagonal tuple, u_2=1, u_odd=0; tiny content at large k.
    for t in (46,100,4096):
        k = (1<<t)+1
        assert v(k+1,2)==1 and 21*(2*k)<k*t
    print("one-sided anchors:",close,spikes,"and boundary doubling")


def pairs():
    # Generate offsets by periods, compare against actual least positive CRT shifts.
    calls = 0
    for p,q in ((2,11),(2,13),(11,13)):
        for d in range(2,44):
            if gcd(d,p*q)>1:
                continue
            def order(x):
                return next(k for k in range(1,d) if pow(x,k,d)==1)
            a,b = order(p),order(p*q)
            offsets = {}
            for h in range(-a,1):
                for n in range(a+6,a+6+b):
                    m = p**(n+h)*q**n
                    offsets[m%d] = m
            group = {pow(p,i,d)*pow(q,j,d)%d for i in range(a) for j in range(order(q))}
            assert set(offsets)==group
            for A in (1,-1,5,17):
                if gcd(A,d)>1:
                    continue
                leading = set()
                for m in offsets.values():
                    k = m-A*pow(d,-1,m)%m
                    assert 1<=k<=m and (d*k+A)%m==0
                    leading.add((d*k+A)//m)
                    calls += 1
                assert leading=={A*g%d for g in group}
                assert Q(d,min(leading))>1
                if A>0:
                    assert min(A*pow(A,-1,d)*g%d for g in group)==1
    assert calls==4140
    # Digits at square positions in base 6; offset zero stays away from 1.
    R = 0
    for n in range(1,201):
        if isqrt(n-1)**2==n-1:
            R += 6**(n-1)
        assert 5*R < 6**n
        assert Q(6**n,6**n-R)<Q(5,4)
    z = Q(1,3)
    for j in range(8):
        a,r = step(j)
        z *= (z+r)/a
        assert v((z-3*r-1).denominator,3)==2**(j+1)
    print("pair checks",calls,"square digits h=0 bounded; denominator order",v(z.denominator,3))


def ratios():
    totals = [0,0,0]
    for seed in (33,121,Q(143,2),Q(401,11),25,28,110,Q(1301,13),Q(55,2),SEED):
        z = Q(seed)
        for j in range(10):
            a,r = step(j)
            n = (z+r)/a
            new = z*n
            B,N = strip(z),strip(n)
            assert B*N==strip(new)
            E = {p:v(z,p)-v(n,p) for p in S}
            ratio = Q(a*N,B)
            assert ratio/(1+r/z)==prod(Q(p)**E[p] for p in S)
            for p in S:
                h = v(z,p)
                assert E[p]==2*h-v(new,p)
                if a%p==0:
                    assert (E[p]==0)==(h==v(new,p)==0)
                if h<0:
                    assert E[p]==v(a,p) and v(new,p)<=2*h
                if p!=2 and h>0:
                    assert v(new,p)>=h+(r%p==0)-(a==p)
                if p==2 and h>0 and a%2==0:
                    assert E[p]==h+v(a,2)>=4
            if j==0:
                if seed==25:
                    assert E[2]==1
                if seed==28:
                    assert E[13]==-1
                if seed==110:
                    assert E[11]==-1
            if seed in (33,121,Q(143,2),Q(401,11)):
                totals[0] += 1
                if min(E[11],E[13])>=0:
                    if (not a%2 and v(z,2)>0) or (a==16 and v(z,2)<0):
                        assert E[2]>=4 and ratio>11
                        totals[1] += 1
                    if j%8 in (1,3) and E[2]==0 and E[a]>=1:
                        assert ratio>11
                        totals[2] += 1
            z = new
    assert totals==[40,8,11]
    # Paid rows, nonzero actual w, rational comparison with a different 3-order.
    z = Q(100,3)
    for a,b,r,n,g,_,y in prefix(9,67,2):
        x = z*(z+r)/(a*g)
        # Compare at every prime in the finite two-row support.
        P = (2,3,7)
        def content(t,u):
            return t*prod(Q(p)**(v(u,p)-v(t,p)) for p in P)
        B,N = content(z,b),content((z+r)/a,n)
        assert B.denominator==N.denominator==1 and B*N==g*content(x,y)
        assert a*N/B == (1+r/z)*prod(Q(p)**(v(y,p)-v(x,p)-2*(v(b,p)-v(z,p))) for p in P)
        z = x
    print("ratio controls",totals,"transient E2=1, E13=-1, E11=-1; paid correction")


def packets():
    # Use wildcards. Even a different choice per matched pair is permitted here.
    u = [0]
    for _ in range(8):
        u += [1-x for x in u]
    stream = [c for bit in u for c in [0,0,0,1,bit,1,None,1]]
    assert [i for i in range(len(stream)-2) if 1 not in stream[i:i+3]]==list(range(0,len(stream),8))
    for w,slack in ((u,0),(stream,16)):
        for d in range(1,len(w)):
            last = -1
            for i,(a,b) in enumerate(zip(w,w[d:])):
                if a is not None and b is not None and a!=b:
                    last = i
                assert i-last<5*d+slack
    print("packet bits",len(stream),"all free-bit choices covered in this prefix")


if __name__ == "__main__":
    packing()
    lifting()
    anchors()
    pairs()
    ratios()
    packets()
    charts()
    compatibility()
    seed()
    traces()
    print("R11-RT-O PASS: finite tests only")
