"""Shadow.md: 纯整数计数、层投影和奇异变量反查。"""
from math import comb, prod
from fractions import Fraction as F
def rank(v):
    rows={}
    for a in v:
        a=list(map(F,a))
        for j,x in enumerate(a):
            if x and j in rows:
                a=[t-x*s for t,s in zip(a,rows[j])]
            elif x:
                rows[j]=[t/x for t in a];break
    return len(rows)
def powers(d,k):
    if d==1: yield (k,);return
    for i in range(k+1):
        for t in powers(d-1,k-i):yield (i,)+t
def phi(k,d):return comb(k+d-2,d-2) if k>=0 else 0
def test():
    c=0
    for m in range(1,7):
        for d in range(3,6):
            for l in range(m+2):
                a=tuple(powers(d-1,l));assert len(a)==phi(l,d)
                if l:
                    s=tuple(powers(d-1,l-1))
                    B=[[sum((j+1)**2 for j in range(d-1)
                            if x==y[:j]+(y[j]+1,)+y[j+1:]) for x in a] for y in s]
                    assert rank(B)==len(s)
                c+=1
    print('graded real product maps',c)
    for m in range(1,100):
        for k in range(m+2):
            for j in range(m+2):
                w=prod(j-k+i for i in range(m+2))
                assert bool(w)==(j>k)
    print('regularizer resonance through m=99')
def ratio(d,m,eff):
    n=sum(max(0,phi(j,d)-phi(j-1,d)/eff) for j in range(m+2))
    return n/comb(m+d,m+1)
if __name__=='__main__':
    test()
    for d in (8,16,32,64,128,256,512):
        m=d
        print(d, 'loss/V',*(f'{float(ratio(d,m,F(i,100))):.5g}' for i in (20,35,45,49)))
