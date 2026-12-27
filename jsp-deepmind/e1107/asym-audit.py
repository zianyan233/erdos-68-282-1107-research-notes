"""重建非对称节点，独立分数核验。"""
from fractions import Fraction as F
import runpy,sys
D=runpy.run_path('shared-data.py')
for p in sys.argv[1:]:
    seen=set();allx={}
    for line in open(p):
        a,*v=line.split();r=int(a)
        xs=sorted(F(*map(int,x.split('/'))) for x in v)
        if len(set(xs))!=len(xs):continue
        if xs[0]<-1:xs=[-x for x in xs[::-1]]
        if xs[0]<-1 or tuple(xs) in seen:continue
        seen.add(tuple(xs))
        try:w=D['weights'](r,xs)
        except AssertionError:continue
        print(r,'nodes',' '.join(str(x) for x in xs), 'min wt', min(w))
        allx[tuple(xs)]=sum(max(1,abs(u.numerator),u.denominator).bit_length() for u in w)
    if allx:
        best=min(allx,key=lambda x:allx[x])
        print('choice',r,' '.join(map(str,best)))
