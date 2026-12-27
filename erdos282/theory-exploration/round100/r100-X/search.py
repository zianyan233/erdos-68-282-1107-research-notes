# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.


from fractions import Fraction as Q
from itertools import product
class V(tuple):
    def __add__(self,o):
        if isinstance(o,int) and o==0:return self
        return V(x+y for x,y in zip(self,o))
    __radd__=__add__
    def __mul__(self,k):
        return V(k*x for x in self)
    __rmul__=__mul__
    def __sub__(self,o):return self+o*(-1)
lab="u v w a b c t iu iv iw hu hv hw A T X".split()
n=len(lab)
var=[V(int(i==j) for i in range(n)) for j in range(n)]
u,v,w,a,b,c,t,iu,iv,iw,hu,hv,hw,A,T,X=var
K=t+u+v+a; M=t+u+w+b; N=t+v+w+c
U=[u,v,w]; Ls=[c,b,a]; I=[iu,iv,iw]; H=[hu,hv,hw]
L=t+sum(U)+a+b+c
G=sum(I)
B=L-G-A
def simplex(eq,obj,exact=True):
    typ=Q if exact else float
    # Construct original slacks with right hand N<=1 on row 0.
    m=len(eq)
    tab=[[typ(x) for x in list(row)+[int(i==j) for i in range(m)]+[int(j==0)]] for j,row in enumerate(eq)]
    tab.append([typ(x) for x in list(-1*obj)+[0]*(m+1)])
    basis=list(range(n,n+m))
    eps=0 if exact else 1e-9
    for _ in range(1000):
        l=next((i for i,v in enumerate(tab[-1][:-1]) if v<-eps),None)
        if l is None:
            opt=[0]*n
            for i,j in enumerate(basis):
                if j<n:opt[j]=tab[i][-1]
            return tab[-1][-1],opt,tab[-1][n:n+m]
        r=min((j for j in range(m) if tab[j][l]>eps),key=lambda j:(tab[j][-1]/tab[j][l],basis[j]))
        basis[r]=l
        fac=tab[r][l]
        pivot=tab[r]=[q/fac for q in tab[r]]
        for j in range(m+1):
            if j==r:continue
            f=tab[j][l]
            if abs(f)>eps:
                tab[j]=[q-f*p for q,p in zip(tab[j],pivot)]
    raise RuntimeError
def make(i,kn,mn):
    eq=[N,3*K-2*M,3*M-2*N,A-t,K-B,B-T,M-T,X-T-2*K+B,3*X-3*T-2*K+B]
    labels="N Kgap Mgap Acap Bmin TgtB TgtM Xcap1 Xcap3".split()
    for j in range(3):
        eq.extend([I[j]-H[j],H[j]-2*I[j],H[j]-U[j],T-L+A+H[j]])
        labels.extend([x+str(j) for x in ['round','double','avail','recover']])
    for j,(p,m,big) in enumerate(zip([v+a,u+a,u+b],[M,N,N],[1,kn,mn])):
        if big:eq.append(T-m-p+2*I[j])
        else:eq.append(T-m+I[j])
        labels.append('pair'+str(j)+('H' if big else 'L'))
    for ix in range(3):
        eq.append(T-L+A+U[ix]+Ls[ix]); labels.append('rc'+str(ix))
    return eq,labels
def display(j,k):
    eq,labels=make(0,j,k)
    score,point,dual=simplex(eq,X)
    from math import lcm
    den=lcm(*(x.denominator for x in dual))
    print(j,k,score,' '.join(name+'='+str(den*x) for name,x in zip(labels,dual) if x))
    assert score<=Q(47,54)
    assert min(dual)>=0
    assert min(sum(row*coeff for row,coeff in zip(eq,dual))-X)>=0
if __name__=='__main__':
    for j,k in product(range(2),range(2)): display(j,k)
