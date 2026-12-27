# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Independent exhaustive row-critical choices; local algebra red team."""
from fractions import Fraction as F
from itertools import product
from math import gcd
from game import words,scores,cases

def brute(w):
    # Derive the P score by maximizing the set of singular rows explicitly.
    # No merging of gaps; do not assume which of each incompatible pair wins.
    pidx=[i for i,c in enumerate(w) if c=='P']
    choices=[]
    conflicts=[]
    for i,j in zip(pidx,pidx[1:]):
        choices.extend(range(i+1,j-1))
        if j-i==4:conflicts.append((i+1,i+2))
    for j in range(len(w)-6):
        if w[j:j+7]=='PDQPQDP':conflicts.append((j+1,j+4))
    best=len(w)
    for bits in product([0,1],repeat=len(choices)):
        bad={i for i,b in zip(choices,bits) if b}
        if any(a in bad and b in bad for a,b in conflicts):continue
        p=0
        for i in reversed(range(len(w))):
            if i in bad:p=(p+1)//2
            if w[i]=='P':p+=1
        best=min(p,best)
    # Count each Q or D source individually, by the number of attenuations
    # strictly earlier than that source.
    q=d=F(0)
    for i,c in enumerate(w):
        if c=='D':
            d+=F(1,2**sum(w[j]!='D' for j in range(1,i,2)))
        if c=='Q':
            q+=F(1,2**sum('Q' not in w[j:j+2] for j in range(i)))
    return best,q,d

def verify_game():
    for n,target,witness in cases:
        # Generate all choices of odd head. Equal-color neighbors have two
        # possible even bridges, different-color neighbors just one.
        strings=set()
        for odd in product('PQ',repeat=n):
            bridge=['D'+(b if a==c else '') for a,c,b in
                    zip('P'+''.join(odd),odd,('Q' if a=='P' else 'P' for a in 'P'+''.join(odd)))]
            for mid in product(*bridge):
                s='P'+''.join(a+b for a,b in zip(mid,odd))
                strings.add(s)
                assert brute(s)==scores(s),s
        assert len(strings)==3**n and strings==set(words(n))
        print('independent masks and weights',len(strings),'matched')

def field_test():
    counts=[0]*4
    for X in (17,19,23,29,31):
        def critical(a,b,g,h,t,w):
            # a--g-->b--h-->X--t-->w; propagate the critical point.
            s=-g*b*pow(2,-1,X)%X
            y=s*(s+g*b)*pow(g*a,-1,X)%X
            z=y*(y+h*X)*pow(h*b,-1,X)%X
            return (z+t*w)%X==0
        units=[b for b in range(1,X)]
        fees=[1,3,5,7]
        for a,b,c in product((8,16,32),units,(8,16,32)):
            for g,h,t,v in product(fees,repeat=4):
                s=-g*b*pow(2,-1,X)%X
                y=s*(s+g*b)*pow(g*a,-1,X)%X
                if (2*y+h*c)%X:continue
                for w in [8,2*b]:
                    if not critical(b,c,h,t,v,w):continue
                    assert (g*b*b-2*h*a*c)%X==0
                    if w==8:
                        counts[0]+=1
                        assert (g*h*c*c+32*t*v*a*w)%X==0
                    else:
                        counts[1]+=1
                        assert (g**3*h*c**3-8192*t*t*v*v*a**3)%X==0
        for A,Z,B in product((8,16,32),units,(8,16,32)):
            for h,t,v in product(fees,repeat=3):
                if not critical(A,Z,h,t,v,Z):continue
                for k,l,m in product(fees,repeat=3):
                    for E in [8,2*Z]:
                        if not critical(Z,B,k,l,m,E):continue
                        counts[2+(E!=8)]+=1
                        assert ((h*k)**2*B**3-256*t*v*l*m*A*A*E)%X==0
    assert min(counts)>0
    print('synthetic finite-prime simultaneous centers A-pure,A-mixed,B-pure,B-mixed',counts)

def true_rows():
    # In particular test the exact valuation rule entering a q-head even
    # when the fee contains q. The samples need not satisfy global support.
    def val(a,p):
        v=0
        while a%p==0:a//=p;v+=1
        return v
    fees=twos=0
    for x in range(3,181):
        for b in range(3*x+1+(x%2),4000,2):
            if gcd(b,x)>1:continue
            n=(b+x-1)//x
            if not n%2:n+=1
            r=x*n-b
            g=gcd(r,b*n)
            assert g==gcd(r,b*b)
            y=r//g
            if y%4==0:
                assert val(2*b+r,2)==1
                twos+=1
            for q in [3,5,7,11,13]:
                if y%q==0 and g%q==0:
                    assert 2*val(2*b+r,q)==2*val(b,q)==val(g,q)
                    fees+=1
    assert twos and fees
    print('actual row derivative tests: dyadic',twos,'shared odd fee and new head',fees)

if __name__=='__main__':
    verify_game()
    field_test()
    true_rows()

