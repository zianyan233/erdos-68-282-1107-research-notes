# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

"""Independent backward lifting, simple-cycle search, and a small reflected-shift check."""
from itertools import product
from math import lcm,gcd
from pathlib import Path
import ast
if not __debug__:raise RuntimeError()
source=Path(__file__).resolve().parents[4]/"math-sprint-20261215/sync-erdos282-odd-greedy-notes/updates/2026-12-21/atg-witt-jets-and-carries/experiments/residues.py"
W=ast.literal_eval(next(line.split('=',1)[1] for line in source.read_text().splitlines() if line.startswith('WORDS =')))
def test(i,j,p,U,V,expect):
    A=(W[i]*2)[j:]
    def step(a,b,x,M):
        assert a%p
        return x*(x+b)*pow(a,-1,M)%M
    def half(x,index,M):
        # p times the output of the next 4 rows modulo M
        for k in range(index,index+3):x=step(A[k],A[k+1],x,M)
        assert A[index+3]==p
        return x*(x+A[index+4])%M
    def inv(z,index,y,M):
        # recover input in a specified regular letter
        t=z
        for k in range(1,M):
            N=p**(k+1)
            err=(half(t,index,N)-p*y)%N
            der=(half(t+p**k,index,N)-half(t,index,N))%N
            assert err%p**k==der%p**k==0
            t+=(-err//p**k*pow(der//p**k,-1,p)%p)*p**k
        assert half(t,index,p**M)==p*y%(p**M)
        return t
    if i==3:
        def decode(x,y):
            def fn(x):
                for k in range(7):x=step(A[k],A[k+1],x,p*p)
                return x*(x+A[8])%(p*p)
            z=[t for t in range(x,p*p,p) if fn(t)==p*y]
            assert len(z)==1
            return z[0]
        B={(x,y):decode(x,y) for x,y in product(U,repeat=2)}
        M=p;pwr=p*p
    else:
        M=p*p
        R={inv(x,0,u,2):(x,u) for x,u in product(U,V)}
        B={}
        for a,b in product(R,repeat=2):
            x,u=R[a]
            if (i,j)==(2,6):
                def end(u):
                    for k in range(4,8):u=step(A[k],A[k+1],u,M)
                    return u
                z=[t for t in range(u,M,p) if end(t)==b]
                if not z:continue
                assert len(z)==1
                B[a,b]=inv(x,0,z[0],3)
            else:B[a,b]=inv(x,0,inv(u,4,b,3),4)
        pwr=p**(3 if (i,j)==(2,6) else 4)
    # Edges labelled with all admissible colours, search simple directed cycles.
    D={}
    for a,b in B:
        for x,y in B:
            if b!=x:continue
            s=(B[a,b]+B[x,y]+A[1])%pwr
            if not s:colours=range(1,M)
            else:
                g=gcd(s,pwr)
                d=min(M,pwr//g)
                colours=range((s//g)%d,M,d)
            for c in colours:
                if c%p:D.setdefault(c,{}).setdefault((a,b),set()).add((x,y))
    found=set()
    for c,G in D.items():
        def visit(path):
            for v in G.get(path[-1],()):
                if v==path[0]:
                    assert len(path)<=2 and v==path[-1][::-1]
                    found.update((c,t) for t in path)
                elif v>path[0] and v not in path:visit(path+[v])
        for t in G:visit([t])
    assert len(found)==expect
    print('PASS',i,j,p,len(B),len(found))
test(0,6,11,[1,3,6,8],[4,5],64)
test(1,5,19,[3,4,9,10,14,18],[1,8,13,15],576)
test(2,6,19,[4,5],[3,6,11,12,13,15,16,17],64)
test(2,4,29,[9,26],[14,25],16)
test(3,7,37,[1,3,11,13,19,21,25,26,30,32],[],100)
test(4,4,37,[4,6,13,34],[17,22],64)
test(4,0,37,[17,22],[4,6,13,34],64)
# Exercise both signs; a large shifted rank splits as d*s with d|t.
L=lcm(*range(1,13))**2
for t,sgn in product(range(1,13),[1,-1]):
    B=L//t
    for u in range(1,200):
        z=B*u+sgn
        assert gcd(z,L)==1
        for r in range(1,110):
            if (t*z)%r:continue
            d=gcd(t,r)
            assert t%d==0 and z%(r//d)==0 and gcd(r//d,L)==1
print('PASS reflected divisors')
