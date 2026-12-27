#!/usr/bin/env python3
"""Exact homogeneous LP. Each expression represents a row <= 0."""
from fractions import Fraction as Q
from math import lcm

class Row(tuple):
    def __add__(self, x): return Row(a+b for a,b in zip(self,x))
    def __sub__(self, x): return Row(a-b for a,b in zip(self,x))
    def __neg__(self): return Row(-a for a in self)
    def __mul__(self,x): return Row(a*x for a in self)
    __rmul__=__mul__
    def __truediv__(self,x): return self*Q(1,x)
    def dot(self,x): return sum(a*b for a,b in zip(self,x))

names='jwykabcuhzlr'
n=len(names)
j,w,y,k,a,b,c,u,h,z,l,r=axes=[Row(Q(i==p) for p in range(n)) for i in range(n)]
zero=r-r
S=j+w+y+k
P=a+w+z
T=b+y+z
Z=b+c+y
d1=h+l+a
d2=k+l+b
v1=j+k+w
u2=j+h+c
e1=b+c+z
e2=P
B=d1+e1+u
x1=d1+u+v1
x2=d2+u2+y
N=d2+e2+y
G=3*x1-2*x2
F=3*x2-2*N
A1=2*(e1-v1)
A2=2*(e2-y)

def simplex(rows):
    # q=r+3S >= 0. Cost q; S<=1. All other RHS are zero.
    keys=list(rows)+['scale']
    mat=[rows[t] if t!='scale' else S for t in keys]
    m=len(mat)
    def shift(v): return v-3*v[-1]*S
    tab=[list(shift(v))+[Q(i==p) for p in range(m)]+[Q(i==m-1)] for i,v in enumerate(mat)]
    tab.append(list(-r)+[Q(0)]*(m+1))
    basic=list(range(n,n+m))
    for _ in range(5000):
        col=next((s for s,v in enumerate(tab[-1][:-1]) if v<0),None)
        if col is None: break
        _,_,idx=min((tab[i][-1]/tab[i][col],basic[i],i) for i in range(m) if tab[i][col]>0)
        basic[idx]=col
        p=tab[idx][col]
        row=tab[idx]=[t/p for t in tab[idx]]
        for i in range(m+1):
            if i==idx or not (v:=tab[i][col]): continue
            tab[i]=[a-v*b for a,b in zip(tab[i],row)]
    else: raise RuntimeError('pivot cap')
    sol=[Q(0)]*n
    for i,v in enumerate(basic):
        if v<n: sol[v]=tab[i][-1]
    sol[-1]-=3*S.dot(sol)
    val=tab[-1][-1]-3
    dual=tab[-1][n:-1]
    # Independently reconstruct A^T y >= c, b^T y <= optimum for the
    # shifted LP. The sole nonzero RHS is the normalization row S<=1.
    assert all(isinstance(t,Q) and t>=0 for t in dual) and dual[-1]==val+3
    aty=sum((shift(v)*t for v,t in zip(mat,dual,strict=True) if t),zero)
    assert min(aty-r)>=0 and dual[-1]-(val+3)<=0
    assert all(v.dot(sol)<=0 for v in mat[:-1]) and min(sol[:-1])>=0
    assert (sol[-1]==val and S.dot(sol)==1) or val==-3
    slack=sum((v*t for v,t in zip(mat[:-1],dual[:-1]) if t),zero)+val*S-r
    assert min(slack)>=0 and slack[-1]==0
    return val,sol,{t:d for t,d in zip(keys[:-1],dual[:-1]) if d},slack

def bounds(level=3):
    # Each tuple of alternatives is a disjunction of rows <=0, not a conjunction.
    rows=dict(G=G,F=F,x12=x1-x2,x23=x2-N,apos=-A1,bpos=-A2,
              rev_M1=r-A1,rev_step=r-v1,rev_A2=r-A2)
    cases={}
    def alt(name,*limits):
        cases[name]=[r-v for v in limits]
    alt('B1',v1-y/2-u,-v1-y/2)
    alt('rev_root',A2-v1,A2+v1-e1)
    alt('rev_Farey',A1-e1,A1+v1-2*(x2-x1))
    for nm,m,X,Y,U,loss,saved in [
            ('V',y,P,u2,b+u,zero,e1),
            ('W',w,T,h+u+j,c+a,h+u,a+u+z),
            ('J',j,Z,a+u+w,z+h,u,h+u+c)]:
        d=j+w+y-m
        rows[nm+'order']=Y-X
        rows[nm+'pos']=m-X
        rows[nm+'hyp']=r-A1-k-m
        rows['P1' if nm=='V' else 'norm'+nm]=r-A1-2*(X-m)+saved
        spec={'div':[zero], 'Pell':[X-2*m], 'int':[-m,m-X], 'half':[-m/2]}
        if level>=1:
            spec['lat']=[-m,m-X-Y+loss]
        for tag,limits in spec.items():
            if len(limits)==1:
                rows[nm+tag]=r-d-limits[0]
            else:
                alt(nm+tag,*(d+v for v in limits))
            if level>=1:
                alt(nm+tag+'+',*(d+v-s for v in limits for s in (U,2*d)))
    for nm,m,t,s in [('E',j+w,b,u),('K',j+y,c,a),('t',w+y,z,h)]:
        alt(nm,m-t,-m)
        if level>=1:
            alt(nm+'ratio',m-t-s,-m)
    if level>=2:
        for tag,m,U in [('W',w,z),('J',j,c),('V',y,z),('Vk',y,c),('Ju',j,u),('Wu',w,u)]:
            rows['res'+tag]=r-A1-k-m+U
        alt('resVlat',A1+k+y-z-c,A1+k-y-z-c+j+w+2*u)
    if level>=3:
        gamma=2*(x2-x1)
        mu=2*(N-x2)
        lam=(w+z+y-gamma)/3
        cases['line']=[r-A1-j-k+z-lam,r-A1-j-k+z,mu-2*lam]
    return rows,cases

def scale(s):
    d=lcm(*(v.denominator for v in s))
    return tuple(int(v*d) for v in s)

def fmt(d):
    return ' '.join(f'{t}:{v}' for t,v in d.items())

def baseline():
    # Certificates express linear combinations of <=0 rows; the remaining
    # coefficients must majorize multiplier*r - target*S coefficientwise.
    I=r+j+2*w-2*b-2*c-2*z
    Bt=r-j-w+b
    Ct=r-j-y+c
    Tt=r-w-y+z
    Pt=r-j-w+2*y-P
    Dt=r-j-w+P-y
    Yt=r-j-w+y
    Qt=r-j-y+T-w
    Wt=r-j-y+w
    for coefs,vecs,den,num in [
        ([3,3,2,3,14],[F,I,Pt,Bt,Dt],22,7),
        ([10,4,3,8,8,16],[G,F,Yt,2*y-P,Ct,Qt],27,5),
        ([4,6,12,2,17,17],[G,F,Tt,Bt,Yt,Wt],48,14)]:
        assert min(coefs)>=0
        diff=sum((Q(m)*v for m,v in zip(coefs,vecs,strict=True)),zero)-den*r+num*S
        assert min(diff)>=0 and diff[-1]==0 and Q(num,den)<=Q(7,22)
        print('[EXACT COMPUTATION] baseline',Q(num,den),'surplus',tuple(map(int,diff)))
    old=(5,7,10,0,0,5,0,0,0,8,0,7)
    assert (A1.dot(old),A2.dot(old),(A1+A2-e1).dot(old))==(2,10,-1)

def paper_certificate():
    """Check every integer combination printed in note 03, sec. 9 (zero RHS)."""
    rows,cases=bounds()
    for key,tag in [('Jlat+','J'),('Wlat+','W'),('Vlat+','V'),
                    ('resVlat','R'),('line','D')]:
        for ix,v in enumerate(cases[key]):
            rows[tag+str(ix)]=v
    certs=[
        ('J0 W0 V0 R0',1,11,dict(J0=2,W0=2,V0=5,R0=2)),
        ('J0 W0 V0 R1',5,87,dict(G=10,F=4,J0=19,W0=19,V0=38,R1=11)),
        ('J0 W0 V1',-3,13,dict(G=1,F=2,J0=4,W0=1,V1=8)),
        ('J0 W0 V2 D0',1,11,dict(VPell=2,V2=6,D0=3)),
        ('J0 W0 V2 D1',0,1,dict(VPell=1,V2=2,D1=1)),
        ('J0 W0 V2 D2',-3,1,dict(G=20,F=26,rev_M1=4,D2=45)),
        ('J0 W0 V3',-3,16,dict(F=1,P1=1,VPell=5,V3=10)),
        ('J0 W1',0,1,dict(W1=1)),
        ('J0 W2',0,1,dict(G=1,P1=1,W2=3)),
        ('J0 W3',-2,5,dict(G=3,F=2,WPell=3,W3=7)),
        ('J1',0,1,dict(J1=1)),
        ('J2',-7,32,dict(F=1,P1=3,resW=9,J2=20)),
        ('J3',-1,6,dict(G=1,JPell=2,J3=4))]
    all_paths={tuple(path.split()) for path,_,_,_ in certs}
    def cover(prefix=()):
        if prefix in all_paths:
            all_paths.remove(prefix)
            return
        key,arity={():('J',4),('J0',):('W',4),('J0','W0'):('V',4),
                   ('J0','W0','V0'):('R',2),('J0','W0','V2'):('D',3)}[prefix]
        for i in range(arity):
            cover(prefix+(key+str(i),))
    cover()
    assert not all_paths
    base,_=bounds()
    for path,num,den,weights in certs:
        assert weights.keys() <= base.keys() | set(path.split())
        assert min(weights.values())>=0 and Q(num,den)<=Q(1,11)
        total=sum((Q(m)*rows[key] for key,m in weights.items()),zero)
        assert total[-1]>0
        excess=total/total[-1]-(r-Q(num,den)*S)
        assert min(excess)>=0 and excess[-1]==0,(path,excess)
    print('[EXACT COMPUTATION] 13 paper certificates; exhaustive branches, zero RHS')

faces=[
    ((10,20,25,0,0,0,10,0,0,30,0,5),(11,19,25,0,0,0,12,0,0,28,0,5),
     (75,135,175,0,0,0,80,0,0,200,30,35)),
    ((0,13,20,0,0,0,0,0,0,17,0,3),(0,13,20,0,0,0,0,0,0,17,1,3))]

def rank(vecs):
    mat=list(vecs)
    i=0
    for col in range(n):
        p=next((p for p in range(i,len(mat)) if mat[p][col]),None)
        if p is None: continue
        mat[p],mat[i]=mat[i],mat[p]
        mat[i]=mat[i]/mat[i][col]
        for p in range(i+1,len(mat)):
            mat[p]=mat[p]-mat[p][col]*mat[i]
        i+=1
    return i

def check_face(rows,dual,slack):
    # An equality leaf lies in the common kernel of all active rows.
    eqs=[rows[t] for t in dual]+[v for d,v in zip(slack,axes) if d]
    for idx,face in enumerate(faces):
        if all(v.dot(p)==0 for v in eqs for p in face):
            assert rank(eqs)==n-len(face)
            assert rank([Row(map(Q,p)) for p in face])==len(face)
            # Each facet has a row forcing its opposite barycentric
            # coefficient nonnegative. Thus no other optimum rays exist.
            tests=list(rows.values())+[-v for v in axes[:-1]]
            for p in face:
                assert any(v.dot(p)<0 and all(v.dot(q)==0 for q in face if q!=p)
                           for v in tests)
            return idx
    raise AssertionError('unexpected optimum face')

def solve(level,expected):
    base,cases=bounds(level)
    count=0
    ties=set()
    hit=False
    def visit(rows,path):
        nonlocal count,hit
        count+=1
        val,sol,dual,slack=simplex(rows)
        if val<=expected:
            if level==3:
                print('  leaf',','.join(path),':',val,fmt(dual))
            if val==expected:
                if level==3:
                    ties.add(check_face(rows,dual,slack))
                if all(min(v.dot(sol) for v in vs)<=0 for vs in cases.values()):
                    hit=True
            return
        gap,name=max((min(v.dot(sol) for v in vs),name) for name,vs in cases.items())
        assert gap>0, ('too small a claimed optimum',val,scale(sol))
        for ix,v in enumerate(cases[name]):
            label=name+str(ix)
            assert label not in rows
            visit({**rows,label:v},path+[label])
    visit(base,[])
    assert hit
    if level==3:
        assert ties=={0,1}
        for face in faces:
            assert all(min(s[:-1])>=0 and S.dot(s)==11*s[-1] for s in face)
            assert all(max(v.dot(s) for s in face)<=0 for v in base.values())
            # A single branch per disjunction works on the entire face.
            assert all(min(max(v.dot(s) for s in face) for v in vs)<=0 for vs in cases.values())
    print('[EXACT COMPUTATION] level',level,'nodes',count,'max r/S',expected,'sigma',1-expected)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('verification requires assertions')
    baseline()
    paper_certificate()
    for ix,target in enumerate([Q(37,129),Q(5,43),Q(3,29),Q(1,11)]):
        solve(ix,target)
    print('[EXACT COMPUTATION] optimal triangle and segment; axes (j,w,y,k,a,b,c,u,h,z,l)')
    for pair in faces:
        for point in pair:
            print(point[:-1], 'r =',point[-1], 'S =',S.dot(point),
                  '(A1,A2,B,x1,x2,N) exponents',tuple(int(v.dot(point)) for v in (A1,A2,B,x1,x2,N)))
        print('---')
    print('[PROVED] binding equation (retain all scale-zero factors):')
    print('A1*(R*J*W*V)^2=(E*K*t*V)^2+(D*u*t*W)^2+(H*u*K*J)^2')
    print('A2*V^2=(D*W*t)^2+(J*H*K)^2; A1*(R*J*W)^2=(E*K*t)^2+A2*u^2')
    print('J^2 | (E*K*V)^2+(D*u*W)^2; W^2 | (E*t*V)^2+(H*u*J)^2; V^2 | (D*t*W)^2+(H*K*J)^2')
    print('unit-constant slices: A1*(J*W*V)^2=(K*t*V)^2+(t*W)^2+(K*J)^2; A1*(W*V)^2=t^2*(V^2+W^2)+1')
    print('[OPEN] These LP faces do not certify integer realizability or sharpness for actual counts.')
