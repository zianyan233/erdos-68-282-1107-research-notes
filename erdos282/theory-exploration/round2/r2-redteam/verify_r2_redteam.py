# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""[EXACT COMPUTATION] Standalone certificates and finite refutation tests."""
import sys
from operator import add as int_add, mul
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, gcd, isqrt, lcm, prod

if not __debug__:
    raise RuntimeError("assertions required")
sys.dont_write_bytecode = True


def log(*args):
    print("[EXACT COMPUTATION]", *args)


class Form(tuple):
    def __add__(self, other):
        return Form(map(int_add, self, other))

    def __neg__(self):
        return self * -1

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, scale):
        return Form(a * scale for a in self)

    __rmul__ = __mul__

    def __truediv__(self, d):
        return self * Q(1, d)

    def __call__(self, point):
        return sum(a * b for a, b in zip(self, point) if a)

    def clear(self):
        scale = lcm(*(i.denominator for i in self))
        return tuple(int(a * scale) for a in self), scale


basis = [Form(int(i == t) for i in range(12)) for t in range(12)]
j,w,y,k,a,b,c,u,h,z,l,r = basis
zero = 0*r
v,U,e,P = j+k+w,j+h+c,b+c+z,a+w+z
B,S,N = h+l+a+e+u,v+y,k+l+b+P+y
X,Y = h+l+a+u+v,k+l+b+U+y
A,D = 2*(e-v),2*(P-y)
E,mu,base = w+z+y-2*(Y-X)-2*j,2*(N-Y),A+j+k-z
width = (10*E-mu)/36
debt = E-3*width
orient = [(y,P,U,b+u,zero,e),(w,b+y+z,h+u+j,c+a,h+u,a+u+z),
          (j,b+c+y,a+u+w,z+h,u,h+u+c)]


def menu():
    # [EXACT COMPUTATION] Reconstruct the homogeneous inequalities, not a saved LP.
    common = [3*X-2*Y,3*Y-2*N,X-Y,Y-N,-A,-D,r-A,r-v,r-D]
    groups = []

    def add(prices, *guards):
        groups.append(tuple(dict.fromkeys([r-x for x in prices]+list(guards))))

    add([v-y/2-u,-v-y/2])
    add([D-v,D+v-e])
    add([A-e,A+v-2*(Y-X)])
    s = j+w+y
    fresh = []
    for m,p,q,t,loss,saved in orient:
        d,g,M = s-m,p-q,4*p-2*m
        common.extend([q-p,m-p,r-A-k-m,r-A-2*(p-m)+saved])
        for vals in [[zero],[p-2*m],[-m,m-p],[-m/2],[-m,m-p-q+loss]]:
            if len(vals)==1:
                common.append(r-d-vals[0])
            else:
                add([d+x for x in vals])
            add([d+x-f for x in vals for f in (t,2*d)])
        def hb(costs,*guards):
            add([d-p+price-f for price in costs for f in (t,2*d)],*guards)
        fixed = [zero,M/6,m/2+g/6,p-m]
        hb(fixed+[(M-g)/3,(M-2*g)/2])
        def cover(lengths,*guards):
            hb(fixed+[cost for L in lengths for cost in
                      (L,(M-g+3*L)/6,(M-2*g+4*L)/6)],*guards)
        for depth in (1,2):
            size = 3*(1+depth)
            lengths = []
            for twos in range(3*(depth-1)+1):
                for ones in range(twos,size+1):
                    zeros = size-ones-twos
                    if zeros >= max(3,ones):
                        weight = sum(comb(f,2) for f in (zeros,ones,twos))
                        lengths.append((size*(m+depth*(p-m))-(ones+2*twos)*g)/weight)
            cover(lengths)
        knots = (0,Q(7,10),Q(8,11),Q(11,15),Q(4,5),1)
        for ratio in (Q(5,7),Q(16,25)):
            C = 3*(ratio*m+(p-m)/ratio)/4
            cover([(i+t0)*C-i*t0*g for i,t0 in zip(knots,knots[1:])],g-C)
        fresh.append(tuple(r-l-2*(p-m)+B-f1-f2
                           for f1 in (zero,m-g) for f2 in (zero,t-2*d)))
    for m,t,t2,loss in [(j+w,b,u,zero),(j+y,c,a,a),(w+y,z,h,zero)]:
        add([m-t,-m])
        add([m-t-t2,-m])
        add([s+k-t,s-k+2*loss])
        common.append(r-A-s+t)
    common.extend(r-A-k-m+t for m,t in ((w,z),(j,c),(y,z),(y,c),(j,u),(w,u)))
    add([A+k-z-c+y,A+k-z-c-y+j+w+2*u])
    for arc,factor in [((E+2*j)/3,2),(4*(E+2*j)/15,5),(4*E/15,5)]:
        add([base,base+arc],mu-factor*arc)
    add([j+w-z+i+f for i in (zero,y-2*j-(12*w-7*z)/36,y-2*j-2*w/21)
         for f in (zero,z-2*w)])
    for m,xx,yy,t in [(j,c,w,z),(w,z,j,c)]:
        area,off = xx+yy-2*m,m+y-xx-t
        for degree in range(1,7):
            alpha = 2*y/(degree+1)-t/degree
            def inv(costs):
                add([off+cost+f for cost in costs for f in (zero,t-2*y)])
            terms = [zero,area-yy,area-alpha]
            inv(terms+[area/2])
            inv(terms)
            if degree in (2,3):
                L = Q(7,10)*(2*y-t)-Q(49,150)*y
                rho = Q(degree,2*degree+1)
                inv([zero,area-yy,area-L,rho*(area-alpha),area-L+rho*(L-alpha)])
    counts = [r-base-f for f in (zero,E/4,(14*E-mu)/48,E/3-A/2)]
    old = tuple(counts+[43*mu-70*E])
    ext = tuple(counts+[r-base-E/12-3*(10*E-2*mu)/116,2*mu-3*E])
    return common,groups,old,ext,fresh


def lp(rows,normal,reward):
    # [EXACT COMPUTATION] Nonnegative coordinates including r. Dictionary
    # rows have their own positive denominators. Last column is RHS.
    data = rows+[normal]
    n = len(normal)
    free = list(range(n))
    basic = list(range(n,n+len(data)))
    tab = [list(row)+[int(i==len(rows)),1] for i,row in enumerate(data)]
    tab.append([-v for v in reward]+[0,1])
    for _ in range(2000):
        col = min((s for s in range(n) if tab[-1][s]<0),key=free.__getitem__,default=None)
        if col is None:
            break
        win = None
        for i,row in enumerate(tab[:-1]):
            if row[col]<=0:
                continue
            if win is not None:
                diff = row[n]*tab[win][col]-tab[win][n]*row[col]
                if diff>0 or (not diff and basic[i]>basic[win]):
                    continue
            win = i
        assert win is not None
        pivot = tab[win]
        pv,den = pivot[col],pivot[-1]
        pivot[col],pivot[-1] = den,pv
        for i,line in enumerate(tab):
            if i==win or not line[col]:
                continue
            f = line[col]
            out = [pv*x-f*t for x,t in zip(line,pivot)]
            out[col],out[-1] = -f*den,pv*line[-1]
            div = gcd(*out)
            tab[i] = [x//div for x in out] if div>1 else out
        free[col],basic[win] = basic[win],free[col]
    else:
        raise AssertionError("cycle")
    last = tab[-1]
    den = last[-1]
    # Audit each dual against original rows, not against the pivot equations.
    assert min(last[:n])>=0 and den>0
    check = [-den*x for x in reward]
    for coeff,idx in zip(last,free):
        if idx>=n:
            check = [x+coeff*t for x,t in zip(check,data[idx-n])]
            if idx==n+len(rows):
                assert coeff==last[n]
    assert min(check)>=0 and (last[n]==0 or n+len(rows) in free)
    point = [Q(0)]*n
    for idx,line in zip(basic,tab):
        if idx<n:
            point[idx] = Q(line[n],line[-1])
    pt,_ = Form(point).clear()
    assert min(pt)>=0
    return Q(last[n],den),pt,Q(check[-1],den)


def dot(t,x):
    return sum(map(mul,t,x))


def solve(label,common,groups,witness,small=False):
    norm,reward = (N,4*N-B) if small else (S,r)
    best = Q(reward(witness),norm(witness))
    assert min(witness)>=0 and norm(witness)>0
    assert all(row(witness)<=0 for row in common)
    assert all(min(row(witness) for row in group)<=0 for group in groups)
    choices = [[f.clear() for f in group] for group in groups]
    nodes = leaves = 0
    fee = Q(0)
    def visit(rows):
        nonlocal nodes,leaves,fee,best,witness
        nodes += 1
        upper,pt,mult = lp(rows,norm,reward)
        if upper>best:
            worst,branch = Q(0),None
            for group in choices:
                violation = None
                for row,scale in group:
                    d = dot(row,pt)
                    if d<=0:
                        violation = None
                        break
                    ratio = Q(d,scale)
                    if violation is None or ratio<violation:
                        violation = ratio
                if violation is not None and violation>worst:
                    worst,branch = violation,group
            if branch is not None:
                for row,_ in branch:
                    assert row not in rows
                    visit(rows+[row])
                return
            assert norm(pt)>0 and reward(pt)==upper*norm(pt)
            assert all(row(pt)<=0 for row in common)
            assert all(min(row(pt) for row in group)<=0 for group in groups)
            best,witness = upper,pt
        leaves += 1
        fee = max(fee,mult)
    visit([f.clear()[0] for f in common])
    if small:
        assert (nodes,leaves,fee)==(97,87,Q(7095,53))
    result = 4-best if small else best
    log(label,result,witness,"nodes/leaves",nodes,leaves,"r-slack",fee)
    return result,witness


def optimize():
    common,groups,old,ext,fresh = menu()
    small = (0,45480882,65711170,0,0,0,2510153,0,0,54837458,0,0)
    full = (22610,53740,66465,0,0,0,25450,0,0,71533,0,9885)
    new = (0,13,18,0,0,0,3,0,0,14,0,1)
    shift = (0,3208251,4584950,0,0,0,995236,0,0,3208251,1535619,381463)
    plus = (0,13,19,1,0,0,4,0,0,14,0,1)
    for pt,cap in zip([shift,plus,new,full,small],[-540383,-2,1,20633,11866729]):
        assert max(f(pt) for f in common)<=0
        assert all(min(f(pt) for f in group)<=0 for group in groups+[old,ext])
        ceilings = [pt[-1]-min(f(pt) for f in group) for group in fresh]
        assert ceilings[0]==cap
        assert (min(ceilings)>=pt[-1])==(pt not in (shift,plus))
        log("A ceilings",ceilings,"r/S",Q(pt[-1],S(pt)))
    original = (0,1002486,1448398,0,0,0,55331,0,0,1190582,0,0)
    assert [f(original) for f in old]==[703728,43983,Q(184783,8),67495,-883218]
    assert min(f(original) for f in ext)==Q(651438,29)
    assert ext[-2](small)==0<ext[-1](small)
    for name,extra in [("original",[old]),("both",[old,ext])]:
        tests = groups+extra+fresh
        val,pt = solve("A j0 "+name,common+[j],tests,new)
        assert val==(Q(4528343,110782159) if name=="original" else Q(69781,1722983))
        assert val>Q(5,4)*Q(1,31)
        log("tightness RV, original, extended",*[min(f(pt) for f in g) for g in (fresh[0],old,ext)])
        assert solve("A full "+name,common,tests,full)[0]==Q(659,9521)
    assert solve("A small",common,groups+[ext],small,True)[0]==Q(57347611,166029510)


def gate():
    ends = [(0,1978537,2804050,0,0,0,584334,0,0,1978537,t,0)
            for t in (0,841157)]
    C = l+D-B
    g = P-U
    for pt in ends:
        assert [f(pt) for f in (P,U,g,A,D,B-l,E,mu,base,width,debt)]==[
            3957074,584334,3372740,1168668,2306048,2562871,3941430,6745480,
            -809869,Q(8167205,9),Q(3657085,3)]
        assert C(pt)==-256823 and (C+debt/12)(pt)==Q(-5588543,36)
        assert C(pt)+max(0,(y+2*U-P)(pt))==-241179
        assert (base+width+debt/12)(pt)==Q(2390207,12)
        assert (base+E/3-A/2)(pt)==-80393
    tests = (E,43*mu-70*E,2*E-mu,debt,g-y,2*(j+w)-b-u,3*y-N,
             e-D-2*u,-C-y/12,-C-debt/12-y/20)
    margins = [min(map(f,ends))-1000*sum(map(abs,f)) for f in tests]
    assert min(margins)>0 and margins[-3:]==[245823,Q(26471,2),Q(174553,36)]
    assert Q(1,20)-Q(3,600)>Q(1,25)
    log("A tube",*margins)
    for t in [Q(3,2),Q(70,43),Q(2)]:
        L = max(Q(2,9),(10-t)/36,(10-2*t)/29)
        assert all(s*L+i*t>=10 for i,s in enumerate([45,36,29,23,19,16,14]))
        assert 2*L<t and 3*L<1
    w0,y0,c0,z0 = 45480882,65711170,2510153,54837458
    theta = Q(c0+z0,w0+y0+z0)
    for size in range(3,81):
        H = Q(2**(size-3)+1,2)
        scale = H/(c0+z0)
        m = [Q(1)]
        roots = []
        for _ in range(size-3):
            roots.append(m[-1]-Q(1,2))
            m.append(roots[-1]+m[-1])
        assert m[-1]==H
        m += [(w0+c0+z0)*scale,H/theta]
        roots += [w0*scale,(c0+y0)*scale,H/theta]
        qlogs = [0]*(size-2)+[c0*scale]
        for i,(M,T,q) in enumerate(zip(m,m[1:],qlogs)):
            s1,s2 = M-roots[i],T-roots[i+1]
            assert min(s1,s2)>=0 and 3*roots[i]<=2*roots[i+1]
            assert T==M+roots[i]-2*q and s1+roots[i]-q==max(M-q,s2+q)
            assert sum(qlogs[:i+1])+2*(s1+s2)>=(1 if i<size-3 else H)
        limit = 2*theta/(2**(size-3)+1)
        assert Q(1,2**(size-1))<=limit==1/m[-1]
        assert limit/(3*Q(2,3)**size)<=16*theta/3*Q(3,4)**size<1


def val(x,p):
    assert x
    n = 0
    while not x%p:
        x //= p
        n += 1
    return n


def clearer(d):
    out = 1
    p = 2
    while p*p<=d:
        if not d%p:
            t = val(d,p)
            d //= p**t
            out *= p**((t+1)//2)
        p += 1
    return d*out


def splice(xs,tail):
    m1,m2,m3 = [clearer(f.denominator) for f in tail]
    i1,i2 = gcd(m1,m2),gcd(m2,m3)
    u1,v1,u2,V = m1//i1,m2//i1,m2//i2,m3//i2
    d1,d2 = xs[0]//(u1*v1),xs[1]//(u2*V)
    J = gcd(v1,u2)
    R,H = gcd(v1//J,d2),gcd(u2//J,d1)
    L = gcd(d2//R,d1//H)
    W,K,Di,Ei = v1//(J*R),u2//(J*H),d1//(L*H),d2//(L*R)
    t = i1//(d1*Ei*K)
    assert xs==(H*L*Di*u1*J*R*W,R*L*Ei*J*H*K*V,R*L*Ei*Di*W*t*V)
    assert gcd(J,W)==gcd(V,J*W)==gcd(Ei,u1)==gcd(K,Di)==gcd(t,H)==1
    norms = []
    for M,x,yy in [(V,Di*W*t,J*H*K),(W,Ei*t*V,H*u1*J),(J,Ei*K*V,Di*u1*W)]:
        assert x>yy>0 and gcd(M,x*yy)==1 and (x*x+yy*yy)%(M*M)==0
        norms.append((x*x+yy*yy)//(M*M))
    qv,qw,_ = norms
    A1 = tail[0]*m1*m1
    assert A1.denominator==1 and qv==tail[1]*m2*m2
    assert qw*qv==(Ei*Di*t*t)**2+A1*R*R*H*H*J**4
    assert A1*(J*R*W)**2==(Ei*K*t)**2+qv*u1*u1
    if isqrt(A1.numerator)**2==A1:
        assert qv*u1*u1>=2*Ei*K*t+1
    return A1,qw,qv


def check_a():
    gate()
    pool = defaultdict(list)
    for i in range(1,10):
        for t in range(10):
            M = i*i+t*t
            if M>96 or M%2==0 or gcd(i,t)>1:
                continue
            for x in range(2,257):
                for yy in range(1,min(65,x)):
                    if (x*x+yy*yy)%(M*M) or gcd(x,yy)!=1:
                        continue
                    re,im = i*i-t*t,2*i*t
                    q1,q2 = re*x+im*yy,re*yy-im*x
                    if q1%(M*M) or q2%(M*M):
                        continue
                    key = (q1//(M*M),q2//(M*M),M.bit_length(),x.bit_length(),yy.bit_length())
                    pool[key].append((i,t,M,x,yy))
    pairs = thin = 0
    for (a0,b0,ml,pl,ql),rows in pool.items():
        if pl-ql-ml+1>=4:
            thin += 1
            assert len(rows)==1
        for (i,t,m,x,vv),(ii,tt,mm,xx,ww) in combinations(rows,2):
            pairs += 1
            d,f,nq = i*ii+t*tt,t*ii-i*tt,a0*a0+b0*b0
            assert 2*d*d>m*mm==d*d+f*f
            assert x*xx+vv*ww==nq*(d*d-f*f)
            assert vv*xx-x*ww==2*nq*d*f
            assert abs(2*nq*d*f)*2**pl<=8*2**ql*x*xx
            assert 0<abs(f)*2**(pl+1)<16*2**(ml+ql)
    assert (sum(map(len,pool.values())),pairs,thin)==(9607,2,1622)
    count = 0
    for i,t,s in combinations(range(2,113),3):
        if (t-1)**2*(s*s+t*t)>=s*s*t*t:
            continue
        if (i-1)**2*(s*s*t*t+i*i*(s*s+t*t))>=i*i*t*t*s*s:
            continue
        xs = (i,t,s)
        splice(xs,[sum(Q(1,n*n) for n in xs[k:]) for k in range(3)])
        count += 1
    xs = 5,13,910
    assert splice(xs,[sum(Q(1,n*n) for n in xs[k:]) for k in range(3)])==(9,1325,29)
    assert count==9401
    # [EXACT COMPUTATION] Quartic rank via evaluations on a unisolvent
    # triangle, reducing mod 101 (full modular rank suffices over Q).
    pivots = {}
    for W in range(5):
        for V in range(5-W):
            t = 1
            L0 = 13*W-5*V-t
            qq = 3*W*V+t*L0
            gg = -6*W*V*L0-t*(W*W+V*V+L0*L0)
            assert 9*W*W*V*V-t*t*(W*W+V*V)-qq*qq==t*gg
            grad = [-6*V*(L0+13*W)-2*t*(W+13*L0),
                    -6*W*(L0-5*V)-2*t*(V-5*L0),
                    6*W*V-(W*W+V*V+L0*L0)+2*t*L0]
            row = [g0*f%101 for g0 in grad for f in (1,W,V,W*W,W*V,V*V)]
            for pos in range(len(row)):
                if not row[pos]:
                    continue
                if pos not in pivots:
                    pivots[pos] = [x*pow(row[pos],-1,101)%101 for x in row]
                    break
                row = [(x-row[pos]*y)%101 for x,y in zip(row,pivots[pos])]
    assert len(pivots)==15
    log("A lifts/pairs/thin/greedy",9607,pairs,thin,count)
    optimize()


def crt(parts):
    M,x = 1,0
    for d,t in parts:
        x += M*((t-x)*pow(M,-1,d)%d)
        M *= d
    return x


def rows(word):
    return [(s,word[(i+1)%len(word)],3 if len(word)==2 and i==1 else 1)
            for i,s in enumerate(word)]


words = [(8,11,16,13,16,11,8,13),(19,20,29,20,19,34,25,34),
         (16,19,32,29,26,23,34,29),(23,24,25,36,23,30,37,30),
         (24,35,36,37,40,27,32,37),(26,43)]


def local(x,p,steps,strict=False):
    # [EXACT COMPUTATION] Local (1) on a representative, with surplus precision.
    m = p**(5+sum(val(a*g,p) for a,c,g in steps))
    for a,c,g in steps:
        if (strict or (2*a)%p==0) and x%p==0:
            return False
        if (x+g*c-a)%p**val(2*a,p):
            return False
        d = p**val(a*g,p)
        num = x*(x+g*c)
        if num%d:
            return False
        m //= d
        x = (num//d)*pow(a*g//d,-1,m)%m
        if (strict or (2*c)%p==0) and x%p==0:
            return False
    return True


def tree(p,n):
    steps = rows(words[0])*n
    depth = 0
    current = [0]
    for i,(a0,_,_) in enumerate(steps):
        if a0%p:
            continue
        delta = (4 if not i else val(a0,2)-1) if p==2 else 1
        current = [t for x in current for t in range(x,p**(depth+delta),p**depth)
                   if local(t,p,steps[:i+1])]
        depth += delta
    m = p**depth
    assert all(local(x,p,steps) for x in current)
    assert set(Counter(x%(m//p) for x in current).values())=={1 if p==2 else 2}
    assert all(sum(local(x+m*i,p,steps,True) for i in range(p))==
               {2:2,11:7,13:12}[p] for x in current)
    return m,current


def blocks():
    cs = [2**550*11**68*13**17,2**165*5**84*17**5*19**136*29**32,
          2**682*13**8*17**2*19**64*23**4*29**17,
          2**229*3**101*5**69*23**136*37**2,
          2**482*3**204*5**72*7**64*37**17,26**2*129]
    for word,C in zip(words,cs):
        den = 1
        for aa,cc,gg in rows(word):
            assert 0<cc*gg<2*aa and gcd(aa,cc*gg)==1
            den = den*den*aa*gg
        assert den==C
    catalogs = [(0,11,{0:[2,9],2:[4,5],6:[1,3,6,8]}),
                (0,13,{0:[4,11],4:[6,9]}),
                (1,29,{0:[11,12,26,27],3:[14,25]}),
                (2,29,{0:[14,25],4:[9,26]}),
                (3,37,{0:[3,10,16,23,27,34],7:[1,3,11,13,19,21,25,26,30,32]}),
                (4,37,{0:[17,22],4:[4,6,13,34]}),
                (5,43,{0:[6,37]})]
    for idx,p,expected in catalogs:
        for start,want in expected.items():
            def block(x):
                dy,ddy = 1,0
                m = p*p
                for aa,cc,gg in (rows(words[idx])*2)[start:]:
                    q,r0 = aa*gg,cc*gg
                    end = q%p==0
                    inv = pow(q//p if end else q,-1,m)
                    ddy = (2*dy**2+(2*x+r0)*ddy)*inv%m
                    dy = (2*x+r0)*dy*inv%m
                    prev,x = x,x*(x+r0)*inv%m
                    if end:
                        return prev%p,x,dy%p,ddy%p
            regular,crit,traps = [],[],[]
            for x in range(p):
                pre,f,df,d2 = block(x)
                if pre==0:
                    traps.append(x)
                elif not f%p:
                    images = {block(x+i*p)[1]//p for i in range(p)}
                    if df:
                        assert len(images)==p
                        regular.append(x)
                        if idx==0 and p==13:
                            assert -d2*pow(df,-2,p)%p=={0:7,4:11}[start]
                    else:
                        crit.append((x,images))
            assert regular==want
            assert crit=={(0,11,6):[(10,{7})],(2,29,0):[(5,{14})]}.get((idx,p,start),[])
            if idx==0:
                assert len(traps)==(1 if p==11 and not start else 4)
    A0 = words[0]*2
    for i in [1,3,5,7]:
        aa,d,cc = A0[i:i+3]
        assert [x for x in range(1,d,2) if (x*(x+d)*pow(aa,-1,2*d)+cc)%(2*d)==d]==(
            [7,9] if d==16 else [1,7])
    b0 = 3533
    for aa,cc,_ in rows(words[0])[:3]:
        digit,rem = divmod(b0+cc,aa)
        assert not rem
        b0 *= digit
    assert not digit%2 and not b0%(13*2288)
    # [EXACT COMPUTATION] Re-enumerate uncertain raw dyadic branches.
    for s,t,counts in [(1,3,[512,0,512,0,0,0,0,0]),(3,2,[512,0]*4),(1,2,[0]*8)]:
        got = [0]*8
        for x in range(2**t,2**14,2**(t+1)):
            mod = 2**14
            for aa,cc,_ in rows(words[0])[s:7]:
                m = gcd(aa,mod)
                if x*(x+cc)%m:
                    break
                mod //= m
                x = (x*(x+cc)//m)*pow(aa//m,-1,mod)%mod
            else:
                got[x%8] += 1
        assert got==counts
    u2 = Q(54,113)
    assert (1+2*u2)/11==Q(221,1243) and (4+2*(5+4*u2)/11)/11==u2
    raw = Q(11,336)*4
    assert Q(3,32)+(Q(3,32)+(Q(1,8)+(Q(1,8)+raw/2)/2)/4)/4==raw
    assert raw/4*Q(221,1243)*Q(4,11)==Q(221,104412)


def arithmetic_b():
    blocks()
    P0 = 2**10*143**2
    previous = {}
    for n in (1,2,3):
        sets = [tree(p,n) for p in (2,11,13)]
        assert [m for m,_ in sets]==[2**(10*n+2),11**(2*n),13**(2*n)]
        sizes = [len(L) for _,L in sets]
        assert sizes==[16**n//2,8**n//2,4**n]
        M,H = prod(m for m,_ in sets),prod(sizes)
        assert M==4*P0**n==H*16*40898**n
        for prime,(m,L0) in zip((2,11,13),sets):
            if previous:
                m0,L1 = previous[prime]
                assert Counter(t%m0 for t in L0)==Counter({t:len(L0)//len(L1) for t in L1})
            if prime==2:
                assert all(sum(local(x+t*m,2,rows(words[0])*n+rows(words[0])[:1])
                               for t in range(4))==2 for x in L0)
        if n>1:
            for p,(m,L0) in zip((2,11,13),sets):
                m0,L1 = previous[p]
                assert Q(len(L0)*m0,m*len(L1))=={2:Q(1,64),11:Q(8,121),13:Q(4,169)}[p]
        previous = dict(zip((2,11,13),sets))
        if n<=2:
            coeffs = [M//m*pow(M//m,-1,m) for m,_ in sets]
            low = min(dot(coeffs,pt)%M for pt in product(*(L for m,L in sets)))
            assert low==[121229,24292165005][n-1]
            if n==2:
                assert not local(low,11,rows(words[0])*n,True)
                end = replay(low,rows(words[0]))
                assert replay(end,rows(words[0]))==replay(low,rows(words[0])*2)
            else:
                assert replay(low,rows(words[0]))%16==5
        steps = rows(words[5])*n
        parts = []
        for p,m,size in [(2,4,1),(3,3,2),(13,13**(n+1),12*2**(n-1)),(43,43**n,2**n)]:
            good = [x for x in range(m) if local(x,p,steps)]
            assert len(good)==size and set(good)!={(x+m//p)%m for x in good}
            parts.append([(m,x) for x in good])
        assert prod(row[0][0] for row in parts)==156*559**n
        assert prod(map(len,parts))==12*4**n
        for chosen in product(*parts):
            replay(crt(chosen)+156*559**n,steps)
        log("B depth",n,"local",sizes,"H",H,"index5",12*4**n)


def replay(x,steps):
    assert x>max(2*steps[0][0],max(aa*gg for aa,_,gg in steps))
    for aa,cc,gg in steps:
        d = (x+aa-1)//aa
        d += 1-d%2
        assert gcd(x,2*aa)==1 and aa*d-x==cc*gg
        assert gcd(aa*d-x,x*d)==gg
        x = x*d//gg
    return x


def lnq(x):
    # [EXACT COMPUTATION] Positive atanh tail, reduced to [1,2].
    def unit(t):
        v = (t-1)/(t+1)
        low = 2*sum(v**i/i for i in range(1,42,2))
        return low,low+2*v**43/(43*(1-v*v))
    x = Q(x)
    assert x>=1
    d = 0
    while x>2:
        x /= 2
        d += 1
    return tuple(a+d*b for a,b in zip(unit(x),unit(Q(2))))


def analytic_b():
    mom = Q(169*sum(comb(66,33+i)*comb(66,33+t)
             for i,t in product(range(-33,34),repeat=2) if (13*i+2*t)%169==0),16**33)
    assert mom==Q(562385637059379684769356452933629117185,2**128)
    l2,h2 = lnq(2)
    l13,h13 = lnq(13)
    lo,hi = lnq(4/mom)
    amin,amax,dmin,dmax = l2/h13,h2/l13,lo/(396*h13),hi/(396*l13)
    assert amax-3*dmin/4<Q(269586,10**6)<Q(269602,10**6)<(amin-dmax)/(1-dmax)
    assert dmin>0 and 2*h13*dmax*Q(5,4)<10*l2
    for p in (2,3,5,11,13):
        for m in range(1,5):
            M = p**m
            for R in range(2,29):
                if gcd(M,R)>1:
                    continue
                for i in range(m+1):
                    d = p**i
                    u0 = Q(R*d,M)
                    nearest = [min(d*a%R,(-d*a)%R) for a in range(1,R)]
                    assert sum(min(1,u0/j)**2 for j in nearest)<=6*u0
    for E0 in range(1,10):
        for ee in range(1,E0+1):
            assert all(1<=ee-i+t<=2*E0 for i in range(ee) for t in range(E0))
    for m,ds,want in [(4,[0,3],6),(8,[3,4],6),(11,[1,3,6,8],36),
                      (11,[4,5],6),(13,[4,11],6),(13,[6,9],6)]:
        assert sum(t*t for t in Counter((a+b)%m for a,b in product(ds,repeat=2)).values())==want
    rs = (Q(16,1024),Q(8,121),Q(4,169))
    assert Q(121,8)**31>Q(4,3)**288
    for n in (64,128):
        M = 4*(1024*143**2)**n
        X0 = 10**n
        H = 512**n//4
        B0 = M//(4*X0)
        assert M*sum(t**(n-n//32) for t in rs)<Q(B0,2)
        bound2 = Q(H*X0,2*M)**2*Q(B0,2*H)**3/(Q(M,H)*Q(3,4)**(9*n-2))
        assert bound2>=Q(4,3)**(9*n-2)/(128**2*X0)
        assert Q(6,16)**(7*n)*Q(36,256)**(n-1)==Q(3,4)**(9*n-2)/H
    log("B B33",mom,"mixed < 269586/10^6 < 269602/10^6 < solo; energies and losses OK")


def graph_test():
    # [EXACT COMPUTATION] A new alternating alphabet f_s=z(z-s)/(3^e*s),
    # s=1,3 and e=1,2 respectively. Both balls map by 3t^2 +/- t.
    def inverse(y0,s,letter,m):
        t = 0
        for _ in range(12):
            t = (2*letter-1)*(y0-3*t*t)%m
        assert (3*t*t+(2*letter-1)*t-y0)%m==0
        return (letter*s+3*s*t)%m
    law = [0]
    m = 1
    for s in (1,3,1,3,3):
        oldm = m
        m *= 3*s
        lifted = []
        for y0,digit in product(law,range(2)):
            x = inverse(y0,s,digit,m)
            assert (x*(x-s)-3*s*s*y0)%(s*m)==0
            lifted.append(x)
        assert len(set(lifted))==len(lifted)
        law = lifted
    for s in (1,3):
        m = 3**10
        for digit in (0,1):
            xs = [inverse(v0,s,digit,m) for v0 in range(24)]
            for d,t in combinations(range(24),2):
                assert val(xs[d]-xs[t],3)==val(d-t,3)+val(3*s,3)
    def order(q):
        return val(abs(q.numerator),3)-val(q.denominator,3)
    for coeffs in product((0,1,3),repeat=3):
        if not any(coeffs):
            continue
        poly = [Q(0),Q(coeffs[0])]
        for s,ai in zip((3,1,3,1,3),coeffs[1:]+(0,1,0)):
            factor = 3*s*s
            new = [Q(0)]*(2*len(poly)-1)
            for i,coeff in enumerate(poly):
                for t in range(i+1):
                    new[i+t] += 3*s*coeff*comb(i,t)*(-s)**(i-t)/factor**i
            new[1] += ai
            if any(poly):
                assert min(order(q) for q in new[2:] if q)==min(
                    order(q)+val(3*s,3)-i*val(factor,3)
                    for i,q in enumerate(poly) if q)
            poly = new
        assert min(order(q) for q in poly[2:] if q)<0
    log("B alternating graph: delayed lifts, distance, 26 stripped-polynomial tests")


def odd_trace(aa,bb):
    heads,fees,bs,ns = [aa],[],[bb],[]
    for _ in range(20):
        digit = (bb+aa-1)//aa
        digit += 1-digit%2
        if aa*digit==bb:
            break
        diff = aa*digit-bb
        gg = gcd(diff,bb*digit)
        aa,bb = diff//gg,bb*digit//gg
        heads.append(aa)
        fees.append(gg)
        ns.append(digit)
        bs.append(bb)
    else:
        raise AssertionError("expected termination")
    for m in range(1,len(heads)):
        G = prod(fees[:m])
        assert G*heads[m]<2**m*heads[0]
        src = [bs[0]]+ns[:m]
        assert prod(src)==G*bs[m]
        rest = bs[m]
        for i in reversed(range(m+1)):
            # [EXACT COMPUTATION] Remove shared bases if latest source is too shallow.
            candidate = gcd(rest,src[i])
            while (t:=gcd(candidate,rest//candidate))>1:
                candidate //= t
            assert not gcd(*bs[i:m+1])%candidate
            rest //= candidate
        assert rest==1
        for i in range(m):
            assert prod(fees[i:m])%(bs[i]//gcd(*bs[i:m+1]))**2==0
        for i in range(m-1):
            aa,B0,C0 = heads[i:i+3]
            g,h0 = fees[i:i+2]
            n,n2 = ns[i:i+2]
            assert aa*n*n+g*h0*C0==g*B0*(n+n2)
            assert ((2*bs[i]+g*B0)**2-(g*B0)**2+4*aa*g*h0*C0)%n2==0
    return heads,fees


def clocks():
    den = 26**2*129
    def num(x):
        t = x*(x+43)
        return t*(t+2028)
    fields = {5:[5,2,1],11:[11,5,3,2,1],29:[29,11,6,5,4,3,2,1],
              41:[41,16,12,9,6,5,4,3,2,1]}
    for p,sizes in fields.items():
        im = set(range(p))
        for size in sizes:
            assert len(im)==size
            im = {num(x)*pow(den,-1,p)%p for x in im}
        assert im=={0}
    assert [num(3*x)//9*pow(den//3,-1,3)%3 for x in range(3)]==[0,2,0]
    for p in [3,*fields]:
        scale = 3 if p==3 else 1
        assert 3877%p
        m = p**14
        inv = pow(den//scale,-1,m)
        for e0 in (1,2,3):
            for unit in (1,2,p+1):
                z0 = x = p**e0*unit
                for i in range(1,2*p*p+1):
                    x = num(scale*x)//(scale**2)*inv%m
                    assert val(x-z0,p)==2*e0+val(i,p)
    H = 9*prod(fields)
    assert H==588555 and H*H==346396988025
    for landing,edges in [(1,34),(H//3,52)]:
        assert 26*2**(edges-1)<=H*H*landing<26*2**edges
    for minimum,threshold in [(3,37),(H//3,53)]:
        assert next(i for i in range(1,60)
                    if H**2*minimum*(1 if i%2 else 2)<26*2**i)==threshold
    for p,sol in [(43,[13,30]),(13,[6,7])]:
        assert [i for i in range(p) if not (i*i+3)%p]==sol
    def lift(p,x,z,K,der):
        assert (4*x**3+258*x**2+7754*x)//z%p==der
        assert (num(x)-den*x)%(z*p*p)==0
        for depth in range(2,K+1):
            m = p**depth
            x, = [t for t in range(x,p*m,m) if not (num(t)-den*t)%(z*m*p)]
        return p**(K+1),x
    for K in (5,9,32):
        seed = crt([(4,3),(9,0),lift(13,113,13,K,7),lift(43,123,1,K,41)])
        if K==5:
            assert seed==798826915100096307
            x = replay(seed,rows(words[5])*6)
            assert replay(x,[(26,23,1)])>x
        if K==9:
            assert seed==2124490080715827776682046299
        m = lcm(26,43,2)*2*(26*129)**K
        x = seed%m
        for i,(aa,cc,gg) in enumerate(rows(words[5])*K):
            assert gcd(x,2*aa)==1 and (x+cc*gg-aa)%(2*aa)==0
            assert x*(x+cc*gg)%(aa*gg)==0
            m //= aa*gg
            x = x*(x+cc*gg)//(aa*gg)%m
            assert gcd(x,2*cc)==1
        assert seed>52
    assert odd_trace(395,3719)==([395,626,1033,1712,1117,2078,2587,5024,2927,1018,283,2,1],
                                [1,1,1,3,1,1,1,3,5,7,25,1])
    assert odd_trace(157,1137)==([157,92,59,28,47,4,7,2,1],[3,3,3,1,15,1,3,3])
    # [EXACT COMPUTATION] Growing finite family breaks a seed-uniform reading.
    for m0 in range(1,11):
        ns = [3**(2**i) for i in range(1,m0+2)]
        t = sum(Q(1,n) for n in ns)
        for digit in ns[:-1]:
            assert Q(1,digit)<t<Q(1,digit-2)
            t -= Q(1,digit)
        assert t==Q(1,ns[-1])
    log("O images, clocks (including p=3), bridges 34/52 refined to 37/53, lifts 5/9/32, cascades")


def root(t):
    return 1+isqrt((t.denominator-1)//t.numerator)


def total(xs):
    return sum(Q(1,n*n) for n in xs)


def terminal(xs):
    t = total(xs)
    for n in xs:
        assert root(t)==n
        t -= Q(1,n*n)
    assert not t


def squares():
    for seed,string in [(Q(73,1089),"221122114442204444444"),(Q(109,1182),None)]:
        levels = [val(seed.denominator,3)]
        incoming = []
        for i in range(20):
            n = root(seed)
            incoming.append(2*val(n,3))
            seed -= Q(1,n*n)
            assert seed>0
            levels.append(val(seed.denominator,3))
            if string and i==12:
                assert not seed.denominator%(7*11*23)
        assert levels==(list(map(int,string)) if string else [1,1,2,2,4,6,6,6,6,6,6,8]+[10]*9)
        assert incoming==(list(map(int,"02022204044024000000")) if string else
                          [0,2,0,4,6,0,0,0,0,2,8,10,0,2,0,2,0,0,0,6])
    xs = [2**128,2**224+1]
    M = prod(xs)
    for i in range(1,10):
        k = 3**((i+2)//3)
        assert M>=2**(64*(i+1)) and M>(2*4**6*(i+2)*k**3)**2
        residue = 1 if i%3 else next(r for r in range(1,k*k) if not (2*r*r+1)%(k*k))
        u0 = (M-1)//k
        u0 -= (u0-residue)%(k*k)
        while gcd(u0,M)>1:
            u0 -= k*k
        x = k*u0
        assert (i+1)*M<(i+2)*x<(i+2)*M and u0>2**64
        M *= u0
        xs.append(x)
        if not i%3:
            assert lcm(*xs)==k*M and total(xs).denominator==M*M
    assert all(y*y>4*x**3 for x,y in zip(xs,xs[1:]))
    # [EXACT COMPUTATION] Common denominator; avoid repeated huge rational gcds.
    L0 = lcm(*xs)**2
    rem = sum(L0//(x*x) for x in xs)
    levels = []
    for n in xs:
        levels.append(max(0,6-val(rem,3)))
        assert rem*(n-1)**2<L0<=rem*n*n
        rem -= L0//(n*n)
    assert rem==0 and levels+[0]==[0,0,0,2,2,0,4,4,0,6,6,0]
    log("O twenty-step debts and 3 complete adaptive blocks",levels+[0])


def chi(a,p,power=2):
    x = Q(a)
    ans = pow(x.numerator*pow(x.denominator,-1,p),(p-1)//power,p)
    assert ans in (1,p-1)
    return 1 if ans==1 else -1


def packet(x,xs,primes):
    error = x-total(xs)
    B0 = 1
    data = {}
    co = list(xs)
    for p in primes:
        sites = [i for i,t in enumerate(xs) if t%p==0]
        if not sites:
            continue
        assert 1<=len(sites)<=2
        ht, = set(val(xs[i],p) for i in sites)
        for i in sites:
            co[i] //= p**ht
        if len(sites)==1:
            B0 *= p**ht
        data[p] = ht,sites
    C0 = 1
    signs = {}
    for p,(ht,sites) in data.items():
        assert (B0**2*x).denominator%p
        pin = len(sites)==1
        t = chi(B0**2*x,p,4) if pin else chi(2,p)
        C0 *= (t*chi(prod(co[i] for i in sites),p))**ht
        s = t*chi(prod(xs[i]//p**ht for i in sites),p)
        if pin:
            s *= chi(B0//p**ht,p)
        signs[p] = s
        loss = val(error.denominator,p)
        assert loss<=2*ht and (s==1 or loss==2*ht)
    assert C0==prod(signs[p]**data[p][0] for p in data)
    return C0,signs


def cuts():
    n = neg = 0
    for hs in product(range(1,4),repeat=4):
        a,b,c,d = (p**ht for p,ht in zip((5,13,17,29),hs))
        for t in (1,2,3,4):
            for coeffs in product([1,2,3],repeat=3):
                x = Q(t*t,(a*d)**2)
                xs = [a*b*coeffs[0],b*c*d*coeffs[1],c*coeffs[2]]
                C,signs = packet(x,xs,(5,13,17,29))
                n += 1
                neg += C<0
                for i,root0 in enumerate(xs):
                    x -= Q(1,root0**2)
                    new,surv = packet(x,xs[i+1:],(5,13,17,29))
                    assert all(signs[p]==sign for p,sign in surv.items())
                    assert C*new==prod(signs[p]**ht for p,ht in zip((5,13,17,29),hs)
                                      if root0%p==0 and p not in surv)
                    C = new
    log("T mixed systems/negative",n,neg)


def prime(t):
    return t>1 and all(t%i for i in range(2,isqrt(t)+1))


def last_label():
    # [EXACT COMPUTATION] Path with pins at all sites, two closing on the last edge.
    q = 41
    d0,d1,d2 = 25,13,17
    B0 = d0*d1*d2
    t = crt([(625,13*17*pow(q,-1,625)),(169,1),(289,1)])
    x = Q(t*t,B0**2)
    assert gcd(t,B0)==1
    u,v = d1*q,d2
    L = 12
    fixed = [(169,d0*d2*pow(t*q,-1,169)),(289,d0*d1*pow(t,-1,289)),(24,13)]
    z = next(i for i in range(1,q*q) if (d0**2+(d1*i)**2)%(q*q)==0)
    for loss,res in enumerate((z,z+q,1)):
        parts = fixed+[(q*q,res)]
        p = crt(parts)
        while p<=u*u+v*v or not prime(p):
            p += prod(m for m,_ in parts)
        assert p%8==5 and p%L==1 and prime(q)
        xs = [d0*q,u*p,v*p]
        assert packet(x,xs,[5,13,17,q,p])[0]==-1
        assert (x-total(xs)).denominator==q**loss*p*p
        log("T pinned last edge L=12, earlier loss",loss,"last prime",p,"floor",u*u+v*v)


def check_t():
    cuts()
    last_label()
    x = Q(4,25)
    for (p,q),loss in zip([(13,157),(13,677),(18013,13),(72613,13),(13,509)],
                          [(0,2),(1,2),(2,0),(2,1),(2,2)]):
        assert prime(p) and prime(q) and p%8==q%8==5
        assert (x-total([5*p,p*q,q])).denominator==p**loss[0]*q**loss[1]
    assert packet(x,[65,13],[5,13])==(1,{5:1,13:1})
    assert (x-total([65,13])).denominator==13
    assert total([7,14,21])==Q(1,36)
    assert total([29,1189])==Q(2,41**2) and chi(2,41,4)==-1 and chi(10,41,4)==1
    terminal([29,1189])
    for L in range(1,80):
        if not L%5:
            continue
        m = 1+3*pow(25,-1,L)%L+3*L
        assert (25*(m-1)-3)%L==0
        u0 = 1+30*L
        assert (Q(2,5)-Q(1,3)-Q(1,15*u0*u0))*u0*u0==L*2*(u0+1)
        assert gcd(u0,2*(u0+1))==1
    p,q = 677,136696793
    assert prime(p) and prime(q) and p%8==5 and q%8==1
    old = total([3,13])
    terminal([3,13])
    for j0 in range(4):
        u0 = 741565489029844529+56*q*q*j0
        assert not (p*p-1)%169 and not (q*q+169)%(p*p) and not (u0*u0+p*p)%(q*q)
        assert chi(u0,q)==-1 and u0%7==1
        xs = [3,13*p,p*q,q*u0]
        terminal(xs)
        diff = (old-total(xs))*u0*u0
        assert diff>0 and diff.denominator==1 and diff%7==0 and gcd(diff.numerator,u0)==1
        assert (total(xs).denominator==1521*u0**2)==(j0!=2)
    t = Q(2,289)
    hits = {13:[],17:[]}
    for i in range(1,25):
        n = root(t)
        for p in hits:
            if n%p==0:
                hits[p].append(i)
        t -= Q(1,n*n)
        assert 0<t<Q(1,(n-1)**2)-Q(1,n*n)
        if i<=4:
            assert n==[13,32,194,2856][i-1]
        if i==4:
            assert t==Q(12143,207523155280896)
            for p,res in ((13,12),(17,6)):
                y0 = t*p*p
                assert y0.numerator*pow(y0.denominator,-1,p)%p==res
            assert chi(12,13,4)==chi(6,17)==-1
    assert hits=={13:[1],17:[4,22]}
    log("T vectors, shadows, 2/289 first 24 hits",hits)


if __name__=="__main__":
    check_a()
    arithmetic_b()
    analytic_b()
    graph_test()
    clocks()
    squares()
    check_t()
    log("all independent checks passed")

