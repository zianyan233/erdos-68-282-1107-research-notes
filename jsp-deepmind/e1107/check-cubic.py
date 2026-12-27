"""独立验证：按 d=f^4 g^5 生成，与 C 的逐素幂递归无关。"""
import re,sys,math
from pathlib import Path
def canonical(N):
    # 允许非互素和有平方因子，用 set 去重，不改变支持。
    a={0}
    f=1
    while f**4<=N:
        g=1
        while f**4*g**5<=N:
            d=f**4*g**5
            z=1
            while d*z**3<=N:
                a.add(d*z**3)
                z+=1
            g+=1
        f+=1
    return sorted(a)
def direct(t):
    if t<2: return True
    k=2
    while k*k<=t:
        if t%k==0:
            if t%k**3:return False
            while t%k==0:t//=k
        k+=1
    return t==1
def check(path):
    full=path.read_text()
    X,na,nt=map(int,re.search(r'X=(\d+) positive_full=(\d+) triples=(\d+)',full).groups())
    A=canonical(X);assert len(A)==1+na
    assert all(direct(t) for t in A)
    assert [a for a in A if a<=10000]==[t for t in range(10001) if direct(t)]
    nr=0
    for k,z in enumerate(A):
        if 3*z>X:break
        j=na
        for i in range(k,len(A)):
            if z+2*A[i]>X:break
            while A[j]+A[i]+z>X:j-=1
            nr+=j-i+1
    assert nr==nt
    print(path, 'full_by_canonical=',len(A)-1,'triples_count=',nr)
    missing=list(map(int,full.split('four_misses: ')[1].splitlines()[0].split()))
    assert max(missing)==2039
    N=10**6
    B=[x for x in A if x<=N]
    mask=(1<<(N+1))-1
    s=1
    for i in range(4):
        t=0
        for y in B: t|=(s<<y)&mask
        s=t
        if i==2:r3=s
    holes=mask^s
    actual=[]
    while holes:
        l=holes&-holes;actual.append(l.bit_length()-1);holes^=l
    assert actual==missing
    assert not ((r3 | r3<<1 | r3<<8 | r3<<16 | r3<<27 | r3<<32 | r3<<64 | r3<<81)>>854778)&1
    assert ((r3 | r3<<1 | r3<<8 | r3<<16 | r3<<27 | r3<<32 | r3<<64 | r3<<81)>>854779)&((1<<(N-854778))-1)==(1<<(N-854778))-1
    print('bitset oracle through',N,'four exceptions',len(actual),'last',max(actual),'last needing min>81 through 1e6',854778)
    reps=re.findall(r'witness (\d+) = (\d+) \+ (\d+) \+ (\d+) \+ (\d+)',full)
    rows=[tuple(map(int,r)) for r in re.findall(r'min (\d+) count (\d+) first (\d+) last (\d+)',full)]
    assert sum(row[1] for row in rows)+len(actual)==X and len(reps)==len(rows)-1
    for j,row in enumerate(reps):
        target,*terms=map(int,row)
        assert target==rows[j+1][3] and rows[j+1][0]==min(terms)
        assert sum(terms)==target and all(direct(t) for t in terms)
    print('all',len(reps),'displayed witnesses independently factored; histogram total OK')
    # 不依赖 C 三项位图，再查大目标的最小项：仅保留不超过目标的二项和。
    for row in [reps[-1],reps[6]]:
        target,z,*_=map(int,row)
        b=[v for v in A if v<=target]
        pairs={x+y for i,x in enumerate(b) for y in b[i:] if x+y<=target}
        minterm=next(u for u in b if any(target-u-v in pairs for v in b))
        assert minterm==z
        print('independent pair test',target,'min',minterm)
if __name__=='__main__':check(Path(sys.argv[1]))
