"""独立检验根和固定时的放大等价和精确计数；测试合数放宽。"""
from collections import defaultdict
from math import gcd,isqrt
def table(s,d):
    H=s*d
    # 9 n < s^3 and 16 n > s^3. Fix first pair sum j.
    low=H**3//16+1
    high=(H**3-1)//9
    T=d**3
    counts=defaultdict(int)
    example={}
    for j in range(1,H):
        R=defaultdict(list)
        for a in range(1,j//2+1):
            b=j-a
            v=a**3+b**3
            if v>=high:continue
            R[-v%T].append((a,b,v))
        for c in range(1,(H-j)//2+1):
            e=H-j-c
            w=c**3+e**3
            if w>=high:continue
            for a,b,v in R.get(w%T,()):
                if low<=v+w<=high:
                    n=(v+w)//T
                    assert d**3*n==v+w and a+b+c+e==H
                    counts[n]+=(1+(a!=b))*(1+(c!=e))
                    example.setdefault(n,(a,b,c,e))
    return counts,example
def tot(j):
    return sum(gcd(i,j)==1 for i in range(1,j+1))
def prime(p):
    return p>=2 and all(p%a for a in range(2,isqrt(p)+1))
if __name__=='__main__':
    for p in range(5,48):
        if not prime(p):continue
        c,_=table(p,1)
        for k in range(2,7):
            if p**k>3300: break
            v,e=table(p,p**(k-1))
            factor=1+3*sum(tot(j) for j in range(2,k+1))
            assert v=={n:t*factor for n,t in c.items()},(p,k)
            print('prime',p,k,'targets',len(v),'base count',sum(c.values()),'ratio',factor,flush=True)
    for s in range(9,84,2):
        if prime(s):continue
        c,_=table(s,1)
        for d in sorted(set([s]+[j for j in range(3,s) if s%j==0 and prime(j)])):
            v,e=table(s,d)
            assert c.keys()<=v.keys()
            if v.keys()!=c.keys():
                n=min(v.keys()-c.keys())
                print('composite extra',s,d,n,e[n])
            else:
                print('composite equal',s,d,len(v))
