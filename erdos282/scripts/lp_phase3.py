#!/usr/bin/env python3
# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""[EXACT COMPUTATION] Exact homogeneous branch certificates for note 05."""
from fractions import Fraction as Q
from math import lcm
from lp_double_transfer import (Row, axes, n, zero, S, P, T, Z, B, u2, A1, x1, x2, N,
                                rank, scale, fmt)
import lp_phase2 as old

j,w,y,k,a,b,c,u,h,z,l,r = axes
STAGES = ('Phase2','+modJ','+lattice','+projective','+HB21/22','+HB-limit')
PAIRS = (('JV',j,c,w,z), ('WV',w,z,j,c))


def bounds(level=5):
    rows, cases = old.bounds()
    def alt(key, limits, guards=()):
        assert key not in cases
        cases[key] = list(dict.fromkeys([r-v for v in limits]+list(guards)))
    if level >= 1:
        lam = 4*(w+z+y-2*(x2-x1)-2*j)/15
        base = A1+j+k-z
        alt('conic_wtv_modJ',(base+lam,base),(2*(N-x2)-5*lam,))
    # D is log area/covolume. D-Y retains the horizontal exception.
    for tag,m,X,Y,t in PAIRS:
        D,off = X+Y-2*m, m+y-X-t
        for d in range(1,7) if level>=2 else ():
            alpha = (2*d*y-(d+1)*t)/(d*(d+1))
            alt(f'L_{tag}{d}', (off+v+f for v in (zero,D/2,D-alpha,D-Y)
                                for f in (zero,t-2*y)))
        if level>=3:
            for d in range(1,7):
                alpha = (2*d*y-(d+1)*t)/(d*(d+1))
                alt(f'Slope_{tag}{d}',(off+v+f for v in (zero,D-Y,D-alpha)
                                      for f in (zero,t-2*y)))
            # Broad rectangular covering followed by a linear-in-t determinant.
            for num,den,d in [(7,10,2),(7,10,3)]:
                q = Q(num,den)
                L = q*(2*y-t)-Q(2,3)*q*q*y
                alpha = (2*d*y-(d+1)*t)/(d*(d+1))
                rho = Q(d,2*d+1)
                vals = (zero,D-Y,D-L,rho*(D-alpha),D-L+rho*(L-alpha))
                alt(f'P_{tag}{num}_{den}_{d}',(off+v+f for v in vals for f in (zero,t-2*y)))
    if level>=4:
        for tag,m,X,Y,U in [('V',y,P,u2,b+u),('W',w,T,h+u+j,c+a),('J',j,Z,a+u+w,z+h)]:
            d,g,M = j+w+y-m,X-Y,4*X-2*m
            def gauss(key,widths,guards=()):
                costs = [zero,M/6,(m+g/3)/2,X-m]
                for L in widths:
                    costs.extend([L,(M-g+3*L)/6,(M-2*g+4*L)/6])
                alt(key+tag,(d-X+v-t for v in costs for t in (U,2*d)),guards)
            for e in [1,2]:
                count = 3*(e+1)
                price = count*(m+e*(X-m))
                widths = []
                # Sorted multiplicities of the powers of the error, including 0.
                for i in range(3,count+1):
                    for t in range(i+1):
                        v = count-i-t
                        if 0<=v<=min(t,3*(e-1)):
                            den = sum(s*(s-1)//2 for s in (i,t,v))
                            widths.append((price-(t+2*v)*g)/den)
                gauss('HB2'+str(e),widths)
            if level>=5:
                for ix,q in enumerate((Q(5,7),Q(16,25))):
                    C = 3*(q*m+(X-m)/q)/4
                    knots = (Q(0),Q(7,10),Q(8,11),Q(11,15),Q(4,5),Q(1))
                    widths = [(i+t)*C-i*t*g for i,t in zip(knots,knots[1:])]
                    gauss('Gaus'+str(ix),widths,(g-C,))
    return rows,cases


def simplex(rows,norm,obj):
    """Integer dictionary with common pivot denominator. r = r+ - r-."""
    keys = list(rows)
    mat = list(rows.values())+[norm]
    factors = [lcm(*(x.denominator for x in v)) for v in mat]
    tab = [[int(x*f) for x in (*v,-v[-1])]+[int(i==len(keys))]
           for i,(v,f) in enumerate(zip(mat,factors))]
    # A positive normalization shift permits negative optima on norm=1.
    cost = obj+4*norm
    assert all(x.denominator==1 for x in cost)
    tab.append([-int(x) for x in (*cost,-cost[-1])]+[0])
    m = len(mat)
    width = n+1
    basic = list(range(width,width+m))
    free = list(range(width))
    den = 1
    for _ in range(10000):
        col = min((s for s in range(width) if tab[-1][s]<0),key=free.__getitem__,default=None)
        if col is None: break
        idx = min((i for i in range(m) if tab[i][col]>0),
                  key=lambda i:(Q(tab[i][-1],tab[i][col]),basic[i]))
        pivot = tab[idx]
        p = pivot[col]
        for i,other in enumerate(tab):
            if i==idx: continue
            v = other[col]
            if v==0 and p==den: continue
            nums = [p*x-v*t for x,t in zip(other,pivot)]
            assert all(x%den==0 for x in nums)
            out = [x//den for x in nums]
            out[col] = -v
            tab[i] = out
        pivot[col] = den
        den = p
        basic[idx],free[col] = free[col],basic[idx]
    else: raise RuntimeError('pivot cap')
    point = [Q(0)]*width
    for i,v in enumerate(basic):
        if v<width: point[v] = Q(tab[i][-1],den)
    minus = point.pop()
    point[-1] -= minus
    sol = Row(point)
    val = Q(tab[-1][-1],den)-4
    dual = {keys[s-width]:Q(tab[-1][i]*factors[s-width],den)
            for i,s in enumerate(free) if width<=s<width+m-1 and tab[-1][i]}
    # Only this unshifted Fraction identity is used to prune a node.
    slack = sum((v*rows[t] for t,v in dual.items()),zero)+val*norm-obj
    assert all(isinstance(v,Q) and v>0 for v in dual.values())
    assert min(slack)>=0 and slack[-1]==0 and min(sol[:-1])>=0
    assert norm.dot(sol)<=1 and all(v.dot(sol)<=0 for v in mat[:-1])
    assert obj.dot(sol)+4*norm.dot(sol)==val+4
    return val,sol,dual,slack


THETA = Q(1245913,3641466)
TOP = (5149,12173,15060,0,0,0,5774,0,0,16072,0,2262)
MID = (55,119,148,0,0,0,58,0,0,168,0,26)
EDGE = (0,1002486,1448398,0,0,0,55331,0,0,1190582,0,0)
SEG4 = tuple((0,1212,1742,0,0,0,364,0,0,1219,t,159) for t in (0,576))
SEG5 = tuple((0,1978537,2804050,0,0,0,584334,0,0,1978537,t,241179)
             for t in (0,841157))


def certify(level,kind,target,face,theta=None):
    """Test all branches of each split; no floating discovery is trusted."""
    base,cases = bounds(level)
    norm = S if kind in ('full','j0') else N
    obj = -B if kind=='threshold' else r
    if kind=='threshold': base['nonneg'] = -r
    if kind=='j0': base['jzero'] = j
    if theta is not None: base['cap'] = B-theta*N
    rays = [Row(map(Q,p)) for p in face]
    assert rank(rays)==len(rays)
    assert all(min(p[:-1])>=0 and norm.dot(p)>0 and obj.dot(p)==target*norm.dot(p)
               for p in rays)
    # One common valid alternative for each menu on the entire proposed face.
    assert all(all(v.dot(p)<=0 for p in rays) for v in base.values())
    assert all(any(all(v.dot(p)<=0 for p in rays) for v in vs) for vs in cases.values())
    count = leaves = ties = 0
    proofs = set()
    mult = Q(0)
    def visit(node,path):
        nonlocal count,leaves,ties,mult
        count += 1
        val,pt,du,sl = simplex(node,norm,obj)
        if val>target:
            gap,key = max((min(v.dot(pt) for v in vs),key) for key,vs in cases.items())
            assert gap>0 and key not in path,(key,val,scale(pt))
            for i,v in enumerate(cases[key]):
                tag = key+'['+str(i)+']'
                assert tag not in node
                visit({**node,tag:v},path+(key,))
            return
        leaves += 1
        mult = max(mult,du.get('nonneg',Q(0)))
        if val<target: return
        ties += 1
        eqs = [node[t] for t in du]+[v for q,v in zip(sl,axes) if q]
        if kind=='j0': eqs.append(j)
        assert rank(eqs)==n-len(rays) and all(v.dot(p)==0 for v in eqs for p in rays)
        tests = {**base,**{'-'+name:-v for name,v in zip('jwykabcuhzl',axes)}}
        facets = []
        for p in rays:
            witness = next(t for t,v in tests.items() if v.dot(p)<0 and
                           all(v.dot(q)==0 for q in rays if p!=q))
            facets.append(witness)
        proofs.add('rank '+str(rank(eqs))+' facets '+','.join(facets)+' dual '+fmt(du))
    visit(base,())
    assert ties and proofs
    print('[EXACT COMPUTATION]',STAGES[level],kind,theta if theta is not None else '',
          'nodes/leaves/ties',count,leaves,ties,
          'max r/S' if norm==S else 'max -B/n' if obj==-B else 'max r/n',target,
          'sigma '+str(1-target) if norm==S else '')
    print('  hull',face)
    for proof in sorted(proofs): print(' ',proof)
    if kind=='threshold':
        assert mult==Q(7095,53)
        print('  max multiplier of -r',mult)


def diagnostics():
    rows,cases = bounds()
    def at(key,p):
        return p[-1]-min(v.dot(p) for v in cases[key])
    assert at('L_JV3',old.TOP)==59 and at('L_JV3',MID)==26
    assert at('P_JV7_10_3',MID)==Q(6674,525)
    assert all(at('HB22V',p)==Q(11,2) and at('Gaus1V',p)==Q(7039,1600)
               for p in old.SEG_B)
    dual = (310*rows['G']+1190*cases['Wlat+'][0]+2137*cases['Vlat+'][0]
            +570*cases['resVlat'][0]+1500*cases['P_JV7_10_2'][8])
    assert dual==5397*r-377*S+1257*k+2120*a+377*b+3067*u+310*h+310*l
    assert (B.dot(EDGE),N.dot(EDGE))==(1245913,3641466)
    # alpha_d increases up to 3 and then decreases on these rays.
    for p in (old.TOP,MID,TOP):
        y0,t0 = p[2],p[9]
        assert 2*y0*2 <= t0*4 and 2*y0*3 >= t0*5
    print('[EXACT COMPUTATION] L_JV3 old/MID 59 26; projective MID 6674/525; '
          'HB22/Gaus1 old segment 11/2 7039/1600; 5397r identity OK')


def main():
    if not __debug__: raise RuntimeError('assertions required')
    diagnostics()
    for i in range(6):
        p = old.TOP if i<2 else MID if i==2 else TOP
        certify(i,'full',Q(p[-1],S.dot(p)),(p,))
    for i,seg in [(3,old.SEG_B),(4,SEG4),(5,SEG5)]:
        certify(i,'j0',Q(seg[0][-1],S.dot(seg[0])),seg)
    certify(0,'cap',-Q(1,351),((0,93,141,0,0,0,0,0,0,117,0,-1),),Q(1,3))
    certify(5,'cap',-Q(2,353),((0,282,449,0,0,0,25,0,0,328,0,-6),),Q(1,3))
    certify(5,'cap',-Q(7,14120),((0,11577,17986,0,0,0,1676,0,0,12797,0,-21),),Q(41,120))
    certify(5,'threshold',-THETA,(EDGE,))
    certify(5,'cap',Q(0),(EDGE,),THETA)
    print('[EXACT COMPUTATION] theta_*',THETA,'sigma_3',1-Q(TOP[-1],S.dot(TOP)))
    print('[OPEN] No matching lower bound; strict gate closed.')


if __name__=='__main__': main()
