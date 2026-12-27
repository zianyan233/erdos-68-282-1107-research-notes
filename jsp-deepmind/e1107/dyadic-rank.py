# 仅作原题逐点的群代数路线校准。M(S) 是 F2[C_q] 支撑于 S 的非零元可有的 (z-1) 阶。
from sys import argv
from itertools import combinations_with_replacement
def allFull(r,X):
    Y=int(X**(1/r))+2
    f={0,1}
    sieve=bytearray(Y+1)
    for p in range(2,Y+1):
        if sieve[p]: continue
        for i in range(2*p,Y+1,p): sieve[i]=1
        c=p**r
        L=[x for x in f if x and x*c<=X]
        for x in L:
            t=x*c
            while t<=X:
                f.add(t)
                t*=p
    return sorted(f)

def mask(S,q):
    if not S or len(S)==q: return S
    h=q//2
    a={x for x in S if x<h}
    b={x-h for x in S if x>=h}
    return mask(a|b,h)|{h+x for x in mask(a&b,h)}

def run(L,r,b):
    q=1<<L; X=round(b*q/(r+1))
    A=allFull(r,X)
    def subsets(k):
        return set(sum(y)%q for y in combinations_with_replacement(A,k))
    M={}
    for i in (range(1,(r+1)//2+1) if r>3 else [1,2,3]):
        S=subsets(i)
        T=mask(S,q)
        assert len(T)==len(S)
        M[i]=T
    pairs=[]
    for i in range(1,(r+1)//2+1):
        if r+1-i not in M:continue
        a=M[i]; c=M[r+1-i]
        al=[u for u in a if q-1-u in c]
        pairs.append((i,len(al),min(al,default=None)))
    print(f'logq={L:2} r={r} Btot={b} count='+' '.join(str(len(t)) for t in M.values())+
       ' wt='+' '.join(str(max(x.bit_count() for x in t)) for t in M.values())+
       ' max='+' '.join(f'{max(t):0{L}b}' for t in M.values())+' split='+str(pairs),flush=True)
if __name__=='__main__':
    for L in range(int(argv[2]),int(argv[3])+1):
        run(L,int(argv[1]),float(argv[4]))


def even(j,L):
    u=(1<<(1<<j))-1
    for z in range(j+1,L):u|=u<<(1<<z)
    return u
def squash(S,L):
    # 第 j 位两两比较，把 1 排到该位为零处
    mask=(1<<(1<<L))-1
    T=S
    for j in reversed(range(L)):
        h=1<<j
        u=even(j,L)
        swap=(~T)&(T>>h)&u
        T ^= swap | (swap<<h)
    return T & mask
def reflect(T,L):
    for j in reversed(range(L)):
        h=1<<j
        u=even(j,L)
        T=((T&u)<<h)|((T>>h)&u)
    return T
def fast(r,L,b):
    q=1<<L; X=round(b*q/(r+1))
    A=allFull(r,X)
    T=1; M={}
    full=(1<<q)-1
    for i in range(1,r+2):
        U=0
        for x in A: U|=T<<x
        T=(U&full)|(U>>q)
        if i>r:break
        V=squash(T,L)
        assert V.bit_count()==T.bit_count()
        if L<=15:
            assert V==sum(1<<j for j in mask({z for z in range(q) if (T>>z)&1},q))
            assert reflect(V,L)==sum(1<<(q-1-j) for j in range(q) if (V>>j)&1)
        M[i]=V
    pairs=[]
    for i in range(1,(r+1)//2+1):
        a=M[i]; c=M[r+1-i]
        V=a&reflect(c,L)
        assert T==full or not V
        pairs.append((i,V.bit_count(),None if not V else f'{(V&-V).bit_length()-1:0{L}b}'))
    print(f'logq={L:2} r={r} Btot={b} #holes={q-T.bit_count()} count='+' '.join(str(t.bit_count()) for t in M.values())+
       ' max='+' '.join(f'{t.bit_length()-1:0{L}b}' for t in M.values())+' split='+str(pairs),flush=True)

