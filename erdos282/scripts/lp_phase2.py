#!/usr/bin/env python3
# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""[EXACT COMPUTATION] Fraction certificates for note 04. No external solvers."""
from fractions import Fraction as Q
from lp_double_transfer import (Row, axes, n, zero, S, P, T, Z, u2, A1, x1, x2, N,
                                bounds as original, faces, rank, simplex, fmt)

j,w,y,k,a,b,c,u,h,z,l,r = axes
STAGES = ('Phase1', '+R', '+conic', '+Gaussian', '+simultaneous')
TOP = (187,383,478,0,0,0,190,0,0,564,0,92)
SEG_C = tuple((0,16,26,0,0,0,0,0,0,23,t,3) for t in (0,4))
SEG_B = tuple((0,45,65,0,0,0,13,0,0,46,t,6) for t in (0,21))


def bounds(level=4):
    rows,cases = original()
    s = j+w+y
    def alt(name,*limits):
        assert name not in cases
        cases[name] = [r-v for v in limits]
    if level >= 1:
        for nm,t,loss,pell in [('E',b,zero,'R_E_pell'), ('t',z,zero,'Rpell_t'),
                               ('K',c,a,'Rpell_K')]:
            alt('R_'+nm,s+k-t,s-k+2*loss)
            rows[pell] = r-A1-s+t
    if level >= 2:
        lam = 4*(w+z+y-2*(x2-x1))/15
        base = A1+j+k-z
        cases['conic_wtv'] = [r-base-lam,r-base,2*(N-x2)-5*lam]
    if level >= 3:
        for tag,m,X,Y,U in [('V',y,P,u2,b+u),('W',w,T,h+u+j,c+a),
                            ('J',j,Z,a+u+w,z+h)]:
            d = s-m
            g,M = X-Y,4*X-2*m
            lengths = (zero,M/6,(M-g)/3,(M-2*g)/2,(m+g/3)/2,X-m)
            alt('HB'+tag,*(d-X+v-t for v in lengths for t in (U,2*d)))
    if level >= 4:
        # One J^2 progression, inverse modulo W^2. The second cap is
        # for the polynomial exception, not another simultaneous saving.
        lam,cap = (12*w-7*z)/36, 4*w/42
        alt('inv6',*(j+w-z+v+t for v in (zero,y-2*j-lam,y-2*j-cap)
                     for t in (zero,z-2*w)))
    return rows,cases


def check_face(face,rows,cases,forced,target):
    """Prove both inclusions: null space + signed facets; common feasible branches."""
    rays = [Row(map(Q,p)) for p in face]
    assert rank(rays) == len(rays)
    assert all(min(p[:-1])>=0 and S.dot(p)>0 and p[-1]==target*S.dot(p) for p in rays)
    assert all(max(v.dot(p) for p in rays)<=0 for v in rows.values())
    assert all(any(max(v.dot(p) for p in rays)<=0 for v in vs) for vs in cases.values())
    assert all(v.dot(p)==0 for v in forced for p in rays)
    assert rank(forced)==n-len(rays), (rank(forced),face)
    tests = {**rows, **{'axis'+str(i):-v for i,v in enumerate(axes[:-1])}}
    facets = []
    for p in rays:
        ok = [key for key,v in tests.items() if v.dot(p)<0 and
              all(v.dot(q)==0 for q in rays if p!=q)]
        assert ok, (p,face)
        facets.append(ok[0])
    return (rank(forced),facets)


def solve(level,target,expected,slice_j=False):
    rows,cases = bounds(level)
    if slice_j:
        rows['jzero'] = j
    count = leaves = 0
    hits = set()
    def visit(node,path):
        nonlocal count,leaves
        count += 1
        val,sol,dual,slack = simplex(node)
        # Independent of the tableau, check a certificate in the ORIGINAL
        # unshifted variables, including free r. Works even at S=0.
        assert all(isinstance(q,Q) and q>0 for q in dual.values())
        surplus = sum((node[t]*q for t,q in dual.items()),zero) - r + val*S
        assert surplus==slack and min(surplus)>=0 and surplus[-1]==0
        if val>target:
            gap,key = max((min(v.dot(sol) for v in vs),key) for key,vs in cases.items())
            assert gap>0 and key not in path, (val,sol)
            for i,v in enumerate(cases[key]):
                label = key+str(i)
                assert label not in node
                visit({**node,label:v},{**path,key:i})
            return
        leaves += 1
        if val==target:
            forced = [node[t] for t in dual]+[v for v,q in zip(axes,surplus) if q]
            if slice_j:
                forced.append(j)
                if level==2:
                    # On this leaf VPell, Vhalf, Vlat+2 and the nonnegative
                    # axes force b+c=0. Verify the implication by exact rank.
                    assert rank(forced+[b+c])==rank(forced)
                    forced.extend([b,c])
            good = [i for i,face in enumerate(expected)
                    if all(v.dot(p)==0 for p in face for v in forced)]
            assert len(good)==1, (level,path,good)
            ix = good[0]
            degree,facets = check_face(expected[ix],node,cases,forced,target)
            hits.add(ix)
            print('  [EXACT COMPUTATION] equality',path,'rank',degree,'facets',facets,
                  'dual',fmt(dual))
    visit(rows,{})
    assert hits==set(range(len(expected)))
    print('[EXACT COMPUTATION]',STAGES[level], 'j=0' if slice_j else 'full',
          'nodes',count,'leaves',leaves,'max r/S',target,'sigma_3',1-target)
    for face in expected:
        print('  [EXACT COMPUTATION] hull after S-normalization:',face)


def paper_check():
    rows,cases = bounds()
    # Pivot-independent check. Keep the nine unaffected paths in note 03
    # (verified by its paper_certificate), replace V0 R0 and the V2 subtree.
    from lp_double_transfer import paper_certificate
    paper_certificate()
    J0,W0,V0,V2,R0 = (cases['Jlat+'][0],cases['Wlat+'][0],cases['Vlat+'][0],
                       cases['Vlat+'][2],cases['resVlat'][0])
    G,F,U,P1,Pell = (rows[t] for t in ('G','F','resW','P1','VPell'))
    I,C = cases['inv6'],cases['conic_wtv']
    assert len(I)==6 and len(C)==3
    certs = [
        (2*F+18*J0+23*W0+56*V0+29*R0+15*I[0],4,47),
        (16*G+24*F+20*U+68*J0+75*V0+122*I[1],1,285),
        (G+89*W0+240*V0+87*R0+108*I[2],23,262),
        (2*G+42*J0+4*W0+261*V0+216*I[3],5,523),
        (4*F+610*W0+1567*V0+622*R0+630*I[4],97,1143),
        (8*G+12*F+10*U+34*J0+1349*V0+1281*I[5],-15,1337),
        (11*Pell+30*V2+15*C[0],1,14),
        (Pell+2*V2+C[1],0,1),
        (2*G+2*P1+4*V2+3*C[2],0,1)]
    for idx,(v,num,den) in enumerate(certs):
        excess = v/v[-1]-r+Q(num,den)*S
        assert v[-1]>0 and min(excess)>=0 and excess[-1]==0, (idx,excess)
        if idx!=2: assert Q(num,den)<Q(23,262)
    assert Q(5,87)<Q(23,262)  # largest of the nine unchanged paths
    print('[EXACT COMPUTATION] 9 replacement certificates; 18 final paths')
    # Separate, pivot-independent top-leaf certificate printed in note 04.
    lhs = (rows['G']+89*cases['Wlat+'][0]+240*cases['Vlat+'][0]
           +87*cases['resVlat'][0]+108*cases['inv6'][2])
    assert lhs == 524*r-46*S+134*k+92*a+64*b+243*u+h+l
    for p in faces[0]:
        assert min(v.dot(p) for v in cases['inv6'])>0
    assert min(v.dot(TOP) for v in cases['inv6'])==0
    assert S.dot(TOP)==1048
    # Quantitative diagnostics are separate from the certified path cover.
    RAY = (0,0,0,11,1,7,0,0,0,8,0,0)
    assert all(f.dot(RAY)<=0 for f in rows.values())
    assert all(min(f.dot(RAY) for f in vs)<=0 for vs in cases.values())
    def limit(key,pt):
        vs = [rows[key]] if key in rows else cases[key]
        return max(-f.dot(pt) for f in vs)
    assert [limit(key,RAY) for key in ('R_E','R_E_pell','R_t','Rpell_t')]==[4,1,3,0]
    assert limit('HBV',(0,1,2,0,0,0,0,0,0,2,1,0))==Q(-1,3)
    assert [f.dot(TOP) for f in (A1,2*(P-y),x1,x2,N)]==[368,938,570,855,1425]
    print('[EXACT COMPUTATION] R ray limits 4,1,3,0; Estermann HBV -1/3')
    print('[EXACT COMPUTATION] independent 524r certificate; inv6 cuts all A vertices')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('verification requires assertions')
    paper_check()
    for stage in range(5):
        if stage<2:
            solve(stage,Q(1,11),faces)
        elif stage<4:
            solve(stage,Q(1,11),faces[:1])
        else:
            solve(stage,Q(23,262),[(TOP,)])
    solve(2,Q(1,14),[SEG_C],True)
    solve(3,Q(3,55),[SEG_B],True)
    solve(4,Q(3,55),[SEG_B],True)
    print('[OPEN] LP equality does not prove a matching count. Strict gate not met.')
