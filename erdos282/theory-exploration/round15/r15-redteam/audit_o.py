# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""No imports from the solver. Work backwards, group by bit masks, peel by degree."""
from collections import defaultdict,deque
if not __debug__:raise RuntimeError("assertions required")
def block(x,phase,m):
    row=(16,11,8,13,8) if phase==0 else (8,11,16,13,16)
    for j in range(3):
        x=x*(x+row[j+1])*pow(row[j],-1,m)%m
    return (x*(x+row[4]))%m
def inverse(L):
    values=[0]
    for i in range(L-1,-1,-1):
        m=13**(L-i)
        data={}
        for r in ((6,9) if i%2==0 else (4,11)):
            for y in values:
                x=r
                q=13
                while q<m:
                    lifts=[z for z in range(x,q*13,q) if (block(z,i%2,q*13)-13*y)%(13*q)==0]
                    assert len(lifts)==1
                    x=lifts[0];q*=13
                assert block(x,i%2,m)==13*y%m
                data[r,y]=x
        values=list(data.values())
        assert len(set(values))==2**(L-i)
    return values
def solve():
    b=inverse(7)
    # lookup mod 169 by additive cosets of the kernel
    table={h*pow(14,z,169)%169:z for h in range(169) if pow(h,12,169)==1 for z in range(13)}
    assert len(table)==156
    mask=defaultdict(int)
    tags=[]
    for edge in range(8192):
        x=b[edge>>6];v=[]
        for j in range(3):
            y=b[(edge>>(4-2*j))&127]
            c=(11*(x+y+11)*pow((x+11)**2,-1,13**7))%(13**7)
            if c%13**6==0:a=-1
            else:
                while c%13==0:c//=13
                a=table[c%169]
            mask[j,a]|=1<<edge
            v.append(a)
        tags.append(v)
    # encode a vertex pair in 22 bits
    out=defaultdict(list);inc=defaultdict(list);alive=set()
    for u,w in enumerate(tags):
        candidates=(1<<8192)-1
        for j,a in enumerate(w):
            if a!=-1:candidates&=mask[j,a]|mask[j,-1]
        while candidates:
            v=(candidates&-candidates).bit_length()-1
            candidates&=candidates-1
            s=((u>>2)<<11)+(v>>2)
            t=((u&2047)<<11)+(v&2047)
            out[s].append(t);inc[t].append(s)
            alive.add((s<<22)+t)
    assert len(alive)==670956
    V=set(out)|set(inc)
    ind={x:len(inc[x]) for x in V};od={x:len(out[x]) for x in V}
    todo=deque(x for x in V if not ind[x] or not od[x])
    while todo:
        x=todo.popleft()
        if x not in V:continue
        V.remove(x)
        for y in out[x]:
            if y in V:
                ind[y]-=1
                if ind[y]==0:todo.append(y)
        for y in inc[x]:
            if y in V:
                od[y]-=1
                if od[y]==0:todo.append(y)
    def diag(x):return x>>11==x%2048
    assert len(V)==2074
    assert sum(od[x] for x in V)==8226
    assert all(diag(x)==diag(y) for x in V for y in out[x] if y in V)
    adj=defaultdict(set)
    for x in V:
        if not diag(x):adj[x>>11].add(x%2048)
    assert all(not (adj[x]&adj[y]) for x in adj for y in adj[x])
    assert sum(len(v) for v in adj.values())==26
    print('PASS: inverse disks + coset masks + degree peeling: 2074 states, 8226 edges; no crossing/triangle')
    # A non-diagonal ambiguity despite fully known tags.
    x=0;y=int('1010101010101',2)
    assert tags[x]==tags[y] and -1 not in tags[x]
    print('negative control: two distinct constant lap addresses, same tags:',tags[x])
if __name__=='__main__':solve()
