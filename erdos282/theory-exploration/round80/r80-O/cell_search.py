# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Check a whole shifted eight-jump template between two hits of each prime."""
from cell import WORDS,characters
from cycle_probe import classes,step

def factors(n):
    if not n%2:
        while not n%2:n//=2
    d=3
    while d*d<=n:
        if n%d==0:
            yield d
            while n%d==0:n//=d
        d+=2
    if n>1:yield n

def roots(a,p):
    a%=p
    if a==0:return (0,)
    if pow(a,(p-1)//2,p)!=1:return ()
    if p%4==3:z=pow(a,(p+1)//4,p)
    else:
        d=p-1
        while d%2==0:d//=2
        x=2
        while pow(x,(p-1)//2,p)==1:x+=1
        f=pow(x,d,p)
        z=pow(a,(d+1)//2,p)
        while z*z%p!=a:z=z*f%p
    assert z*z%p==a
    return (z,p-z)

def bridge(p,heights):
    # The two hits are at the first and penultimate heights.
    B={(-heights[-1])%p}
    for x,y in reversed(list(zip(heights[1:-2],heights[2:-1]))):
        B={b for c in B for s in roots(y*y+4*x*c,p)
           if (b:=(s-y)*((p+1)//2)%p)}
        if not B:return False
    return True

def check(T,i,j):
    W=WORDS[i][:-1]+WORDS[j]
    for x in (62,59,56,61,53,64,67,58):
        if W.count(x)<2:continue
        for p in factors(T+x):
            if p<=13:continue
            ix=[k for k,y in enumerate(W[:-1]) if x==y]
            for a,b in zip(ix,ix[1:]):
                if not bridge(p,[v-x for v in W[a:b+2]]):return p
    return 0

def screen(limit):
    Q=[{t:{int(i) for i in key} for key,ts in classes(m).items() for t in ts} for m in (49,11,13)]
    cls=[characters(w) for w in WORDS]
    count=0;hits=[]
    for T in range(120,limit+1,60):
        L=set.intersection(*(S[T%len(S)] for S in Q))
        L={i for i in L if all(pow(c,(p-1)//2,p)==1 for x,c in cls[i] for p in factors(T+x))}
        if not L:continue
        count+=1
        E={(i,j) for i in L for j in L if not check(T,i,j)}
        if E:hits.append((T,E))
    return count,hits

def parity(T,i,j):
    S=set(range(1,128,2))
    for h in i,j:
        w=WORDS[h]
        for x,y in zip(w,w[1:]):
            S={c for b in S for c in step(128,(x+T)%128,(y+T)%128,b) if c%2}
    return S

if __name__=='__main__':
    n,h=screen(10**6)
    assert n==836
    assert h==[(56040,{(4,0),(0,0)}),(482040,{(0,1),(0,0)}),
               (684060,{(0,1),(0,0)}),(786000,{(0,0)})]
    print("menus nonempty",n,"remaining pairs",h)
    final=[(T,i,j) for T,E in h for i,j in sorted(E) if parity(T,i,j)]
    print("including odd moving denominator mod 128:",final)
    assert final==[(684060,0,0),(684060,0,1)]
    assert list(factors(684060+58))==[342059]
    assert not bridge(342059,[0]+[x-58 for x in WORDS[0][:-1]*3+WORDS[1]])
    print("0001 impossible at T=684060 by p=342059")
