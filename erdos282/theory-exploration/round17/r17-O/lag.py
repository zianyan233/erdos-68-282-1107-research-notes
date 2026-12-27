# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
from pathlib import Path
import sys
from itertools import product

sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'round15/r15-O'))
from verify import words
if not __debug__:raise RuntimeError('assertions required')
def trim(E):
    ns=[]
    while True:
        ns.append(len(E))
        S={x for x,y in E};T={y for x,y in E}
        e={(x,y) for x,y in E if x in T and y in S}
        if E==e:return E,ns
        E=e
def graph(L=6,d=2,m=3):
    W={tuple(int(x in (9,11)) for x in v):b for v,b in words(L).items()}
    def tag(v):
        h=0
        while v%13==0:v//=13;h+=1
        return v,min(m,max(0,L-h))
    G=set()
    for u in product((0,1),repeat=L+2):
        x=W[u[:-2]]
        a,r=tag(x+W[u[2:]]+11)
        for v,y in W.items():
            b,s=tag(x+y+11)
            t=13**min(r,s)
            if pow(a,12,t)==pow(b,12,t):G.add(((u[:-2],v[:-2]),(u[2:],v[2:])))

    allowed={(x+t[-2:],y+b[-2:]) for (x,y),(t,b) in G}
    E=set()
    for u,v in allowed:
        for tail in product((0,1),repeat=2*d):
            w=v+tail
            if (u,w[2*d:]) in allowed:
                E.add(((u[:-2],w[:-2]),(u[2:],w[2:])))
    return trim(E)
if __name__=='__main__':
    E,ns=graph()
    assert ns==[12587,115,20,16]
    assert E=={(((a*2)[:6],((a*3)[2:10])),((a*2)[2:6]+(a*2)[6:8],(a*3)[4:12])) for a in product((0,1),repeat=4)}
    print('PASS: unpruned two-lag edges and simultaneous peel',ns,'; exactly 16 period-two lap edges')
