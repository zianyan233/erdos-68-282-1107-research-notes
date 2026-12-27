# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Exact product-graph certificate. No project imports or external data."""
from itertools import product

if not __debug__:
    raise RuntimeError("Assertions required")
p=13
cycle=(16,11,8,13,8,11,16,13)  # rotate to phase four
allowed=((6,9),(4,11))

def block(x,j,m):
    """Input at precision m, output at precision m/13, or None."""
    if x%13 not in allowed[j%2]:
        return None
    for i in range(j*4,j*4+4):
        a,r=cycle[i%8],cycle[(i+1)%8]
        v=x*(x+r)
        if a==13:
            assert v%13==0
            return v//13%(m//13)
        x=v*pow(a,-1,m)%m
    raise AssertionError

def read(x,d):
    w=[]
    for j in range(d):
        w.append(x%p)
        x=block(x,j,p**(d-j))
        if x is None:
            return None
    return tuple(w)

def lift(d):
    table={():0}
    for j in range(d):
        next_table={}
        for w,x in table.items():
            for h in range(p):
                y=x+h*p**j
                v=read(y,j+1)
                if v is not None:
                    assert v[:-1]==w and v not in next_table
                    next_table[v]=y
        table=next_table
        assert len(table)==2**(j+1)
    return table

def tag(x,y):
    m=p**5
    c=11*(x+y+11)*pow(x+11,-2,m)%m
    if c==0:
        return (0,0)
    b=5
    while c%13==0:
        c//=13
        b-=1
    b=min(b,3)
    return (b,c%p**b)

def main():
    table=lift(5)
    # A second exhaustive enumeration, independent of the lifting order.
    flat=[x for x in range(p**5) if read(x,5) is not None]
    assert flat==sorted(table.values()) and len(flat)==32
    edges={(x,y):tag(x,y) for u,x in table.items() for v,y in table.items()
           if u[2:]==v[:3]}
    # Check both exact centers of every seven-symbol word.
    assert len(edges)==128
    full=set()
    for w,x in lift(7).items():
        y=block(block(x,0,p**7),1,p**6)
        assert table[w[2:]]==y and table[w[:5]]==x%p**5
        full.add((x%p**5,y))
    assert full==set(edges)
    # Match any possible common unit; even a vanishing residue is allowed.
    pairs={((x,a),(y,b)) for (x,y),(a,b) in product(edges,repeat=2)
           if (edges[x,y][1]-edges[a,b][1])%p**min(edges[x,y][0],edges[a,b][0])==0}
    counts=[]
    while True:
        counts.append(len(pairs))
        tail={e[0] for e in pairs}
        head={e[1] for e in pairs}
        new={e for e in pairs if e[0] in head and e[1] in tail}
        if new==pairs:
            break
        pairs=new
    assert counts==[1414,214,170,128]
    assert pairs=={((x,x),(y,y)) for x,y in edges}
    print("32 states, 128 edges; paired edge counts:",counts)
    print("PASS: every surviving paired edge is diagonal; center forced by 7 unit labels.")
    print("No inference of existence or impossibility of an ordinary U orbit.")

if __name__=="__main__":
    main()
