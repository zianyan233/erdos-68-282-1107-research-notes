"""M 特化：反对角有理矩阵的全消去，整数余子式和逐行验证。"""
from bins import tables,verify
from math import gcd,log2
from fractions import Fraction as F

def det(a):
    a=[row[:] for row in a];n=len(a)
    u=1;v=1
    for j in range(n-1):
        p=next((i for i in range(j,n) if a[i][j]),None)
        if p is None:return 0
        if p!=j:a[p],a[j]=a[j],a[p];v*=-1
        for i in range(j+1,n):
            for z in range(j+1,n):
                t=a[i][z]*a[j][j]-a[i][j]*a[j][z]
                assert t%u==0
                a[i][z]=t//u
        u=a[j][j]
    return v*a[-1][-1]

def vector(T,b):
    a=[[b[T+l-j] for j in range(T+1)] for l in range(1,T+1)]
    c=[(-1)**j*det([row[:j]+row[j+1:] for row in a]) for j in range(T+1)]
    g=gcd(*c)
    if not g:return
    return [x//g for x in c]

def check():
    for T in (2,3,4,6,10,16):
        for m,s in ((1,1),(1,3),(2,5),(4,10),(8,20)):
            D,b=tables(m,s,2*T)
            a=vector(T,b)
            if not a:print('defect',T,m,s);continue
            h,M,z,r,u=verify(D,b,a)
            assert not any(u[T+1:2*T+1])
            print(T,m,s,'h',h,'log2 M',round(log2(abs(M)),1),'ratio',round(log2(abs(M))/(T*s),2),'terms',sum(bool(x) for x in a),'a',a if T<=3 and m<=2 else '-')
if __name__=='__main__':check()
