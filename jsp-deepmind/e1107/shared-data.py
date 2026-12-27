"""有理节点在 [-1,1]，严格分数核验，生成只用内核判等和 ring 的 Lean 源。"""
from fractions import Fraction as F
from math import lcm
import sys
from pathlib import Path
def weights(r,xs):
    wt=[]
    for i,x in enumerate(xs):
        c=[F(1)]
        h=F(1)
        for j,z in enumerate(xs):
            if i==j: continue
            h*=x-z
            c=[v-z*w for v,w in zip([0]+c,c+[0])]
        wt.append(sum(v/F(j+1) for j,v in enumerate(c) if j%2==0)/h)
    assert len(xs)<r and min(xs)>=-1 and min(wt)>0
    assert all(sum(w*x**j for w,x in zip(wt,xs))==F(1-j%2,j+1) for j in range(r+1))
    return wt
def lean(r,xs):
    w=weights(r,xs)
    u=[(1+x)/2 for x in xs]
    ws=[(r+1)*v/x.denominator**r for x,v in zip(u,w)]
    D=lcm(*(v.denominator for v in ws))
    cs=[int(v*D) for v in ws]
    C=lcm(*cs)
    name=f'rule{r}'
    print(r,'D',D,'C',C)
    rows=',\n     '.join(f'⟨{c},{x.denominator},{x.numerator}⟩' for c,x in zip(cs,u))
    rc='|'.join(['rfl']*len(xs))
    body=f"""import SharedWindow

/-! 真分数核验不作为假设；下面是整数的独立恒等式。 -/
namespace Erdos1107.Shared
set_option maxHeartbeats 4000000 in
def {name} : Rule {r} where
  D := {D}
  C := {C}
  rows :=
    [{rows}]
  pd := by decide
  pc := by decide
  length := by decide
  valid := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with {rc} <;> unfold Node.good <;> decide +kernel
  eqn := by
    intro X T
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Node.term]
    ring

theorem original{r} {{m H : ℕ}} (hm : 0<m) (h : {name}.bound*m^{3*r}<H) :
    SumOfRPowerful {r} (m*H^{r+1}) :=
  {name}.original (by decide) hm h

#print axioms {name}
#print axioms original{r}
end Erdos1107.Shared
"""
    Path(f'Shared{r}.lean').write_text(body)
def gen(r,t):
    xs=list(map(F,t.split()))
    lean(r,[-v for v in xs[::-1]]+([F(0)] if r%2==0 else [])+xs)
if __name__=='__main__':
    for spec in sys.argv[1:]:
        a,b=spec.split(':')
        if a.endswith('a'):lean(int(a[:-1]),list(map(F,b.split())))
        else:gen(int(a),b)
