# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


from fractions import Fraction as Q
from itertools import product


def transpose(a):
    return tuple(zip(*a))


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def mv(a,v):
    return tuple(dot(row,v) for row in a)


def mm(a,b):
    return tuple(tuple(dot(row,col) for col in transpose(b)) for row in a)


def power(a,n):
    if n<0:
        raise ValueError
    b = tuple(tuple(int(i==j) for j in range(len(a))) for i in range(len(a)))
    for _ in range(n):
        b=mm(a,b)
    return b


def det(a):
    if len(a)==1:
        return a[0][0]
    return sum((-1)**i*v*det(tuple(row[:i]+row[i+1:] for row in a[1:])) for i,v in enumerate(a[0]))


def vectors(d,k):
    return [v for v in product(range(-k,k+1),repeat=d) if any(v)]


def check2():
    # Mixed 2/3/4 runs, changing the middle row through all 16 shifts.
    gaps = []
    for phase in range(16):
        ds = ([2,2,3,2,4,2,3,2,2,4,3,2,2,3,3,4]*5)[phase:phase+48]
        poles = {24:1,25:1}
        for j in range(24,48):
            poles[j+2] = ds[j]*poles[j+1]-poles[j]
        for j in range(23,-1,-1):
            poles[j] = ds[j]*poles[j+1]-poles[j+2]
        M = ((1,0),(0,1))
        for j,d in enumerate(ds):
            M=mm(((0,1),(-1,d)),M)
            assert mv(M,(poles[0],poles[1])) == (poles[j+1],poles[j+2])
            assert 1<=poles[j] and poles[j]<=4*poles[j+1] and poles[j+1]<=4*poles[j]
        assert det(M)==1
        small=vectors(2,6)
        assert not set(small).intersection(mv(transpose(M),v) for v in small)
        gaps.append(min(abs(dot(v, (poles[j],poles[j+1]))) for v in small for j in (0,48)))
    assert min(gaps)>100
    print("exchange bridges",len(gaps),"minimum endpoint gap",min(gaps))


def check3():
    # Exact integral bridges using positive rational endpoint approximants.
    # The cubic has sign changes in the intervals indicated in the report.
    f=lambda x:x**3-x*x-2*x+1
    for a,b in ((Q(-3,2),-1),(0,Q(1,2)),(Q(3,2),2)):
        assert f(a)*f(b)<0
    A=((0,1,0),(0,0,1),(-1,2,1))
    inv=((2,1,-1),(1,0,0),(0,1,0))
    assert mm(A,inv)==power(A,0)
    # Rather than round approximate eigenvectors, isolate lambda and mu exactly.
    def bisect(a,b):
        for _ in range(145):
            c=(a+b)/2
            if f(c)*f(a)<0: b=c
            else:a=c
        return (a+b)/2
    l=bisect(Q(3,2),Q(2))
    m=bisect(Q(0),Q(1,2))
    v=tuple(l**j+m**j for j in range(3))
    left=mv(power(inv,36),v)
    right=mv(power(A,36),v)
    M=power(A,72)
    assert mv(M,left)==right and det(M)==1
    small=vectors(3,4)
    assert not set(small).intersection(mv(transpose(M),v) for v in small)
    gap=min(abs(dot(u,w)) for u in small for w in (left,right))
    assert gap>1000
    z=left
    for _ in range(72):
        assert all(t>0 for t in z)
        assert z[0]+2*z[1]+z[2] > 0 and 2*z[0]>0
        z=mv(A,z)
    assert z==right
    print("cubic bridge steps",72,"endpoint gap floor",int(gap))


def direct():
    # Genuine integer exchange with no zero of the polynomial output on R^2.
    x,y = 1,2
    seq=[]
    for i in range(7):
        z,r=divmod(y**4-1,x)
        assert not r
        seq.extend((x*x+1,x**4+1))
        x,y=y,z
    suffix=Q(0)
    for n in reversed(seq[4:]):
        suffix+=Q(1,n*n)
        assert suffix*n*n>=1 and suffix*(n-1)**2<1
    print("marker-free ordinary suffix length",len(seq)-4)


if __name__=="__main__":
    assert __debug__
    check2()
    check3()
    direct()

