# 按无分母整数恒等式复查局部中心表；生成 Lean 的有限检查，未用符号包。
import sys
def five(p,a):
    v=[a-i for i in range(5)]
    return [__import__('math').prod(v[:i]+v[i+1:]) for i in range(5)]
def four(x,y,t):
    b,c,d,e,f=t
    def l(x,y):return e-(2*y+x)*d+(y*y+2*x*y)*c-x*y*y*b
    return (f-2*(x+y)*e+(x*x+4*x*y+y*y)*d-2*x*y*(x+y)*c+x*x*y*y*b,l(x,y),l(y,x))
def two(p,x,c):
    r=[pow(i,-1,p) for i in x]
    S=sum(r)
    return (c+2*S*S-sum(i*i for i in r))%p==0 and all((2*S-i)%p for i in r)
def run():
    rows={}
    for line in open('finite-pairs.log'):
        p,kind,a,x,proof=line.split()
        p=int(p);a=int(a)
        x=tuple(map(int,x.split(',')))
        assert len(set(x))==len(x) and all(0<=j<p for j in x)
        if kind=='quad':
            assert two(p,x,a)
        else:
            t=five(p,a if kind=='cauchy' else p-2)
            f,u,v=four(*x,t)
            assert f%p==0 and u%p and v%p
            if kind=='shift':assert 0 not in x
        assert (p,kind,a) not in rows
        rows[p,kind,a]=x
    out=[]
    for p in range(7,59):
        if any(p%i==0 for i in range(2,p)):continue
        xs=[rows[p,'cauchy',a] for a in range(5,p)]
        y=rows[p,'shift',0]
        print(p,'normal',len(xs),'shift',*y)
        xs[p-7]=y
        out.append((p,xs))
    z=[]
    for p in [7,11,13,17,19]:
        for c in range(p):
            x=next(tuple((pow(i,-1,p)*t)%p for i in v) for (q,k,d),v in rows.items() if q==p and k=='quad'
                for t in range(1,p) if (d*t*t-c)%p==0)
            assert (c+2*sum(x)**2-sum(i*i for i in x))%p==0
            assert all((2*sum(x)-i)%p for i in x)
            z.append((p,c,list(x)))
    print('rows',len(rows),'separate quad residues',len(z))
    return out,z
def lean(out,z):
    out1=['  ({} : ℕ, {})'.format(p,xs) for p,xs in out]
    out2=['  ({}, {}, {})'.format(*row) for row in z]
    w=open('PairTables.lean','w')
    print("""import Mathlib.Data.Nat.Prime.Defs

/-! 7..53 的两对中心和 7..19 的二次方程证书；全在自然数内核约化。 -/
namespace Erdos1107.PairTables

def valid (p a x y : ℕ) : Bool :=
  let b := (a-1)*(a-2)*(a-3)*(a-4)
  let c := a*(a-2)*(a-3)*(a-4)
  let d := a*(a-1)*(a-3)*(a-4)
  let e := a*(a-1)*(a-2)*(a-4)
  let f := a*(a-1)*(a-2)*(a-3)
  let u := fun i j : ℕ => (e+(j*j+2*i*j)*c)%p != ((2*j+i)*d+i*j*j*b)%p
  (x < p && y < p && x != y && (a+2 != p || x*y%p != 0) &&
   (f+(x*x+4*x*y+y*y)*d+x*x*y*y*b)%p == (2*(x+y)*e+2*x*y*(x+y)*c)%p &&
   u x y && u y x)

def ordinary : List (ℕ × List (ℕ × ℕ)) := [""",file=w)
    print(',\n'.join(t.replace(' : ℕ,',',') for t in out1)+']',file=w)
    print("""
def quad : List (ℕ × ℕ × List ℕ) := [""",file=w)
    print(',\n'.join(out2)+']',file=w)
    print("""
def good (p c : ℕ) (l : List ℕ) : Bool :=
  (l.length == 2 || l.length == 3) && l.eraseDups.length == l.length &&
  l.all (fun i => 0 < i && i < p && (2*l.sum)%p != i) &&
  (c+2*l.sum*l.sum)%p == (l.map (fun i => i*i)).sum%p

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem all_ordinary :
    ordinary.map Prod.fst = [7,11,13,17,19,23,29,31,37,41,43,47,53] ∧
    ordinary.all (fun (p,l) => l.length == p-5 &&
      l.zipIdx.all (fun ((x,y),i) => valid p (i+5) x y)) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem all_quad :
    quad.map (fun (p,c,_) => (p,c)) =
      [7,11,13,17,19].flatMap (fun p => (List.range p).map (fun i => (p,i))) ∧
    quad.all (fun (p,c,l) => good p c l) = true := by
  decide +kernel

#print axioms all_ordinary
#print axioms all_quad
end Erdos1107.PairTables""",file=w)
    w.close()
if __name__=='__main__':
    out,z=run()
    if '--lean' in sys.argv:lean(out,z)
