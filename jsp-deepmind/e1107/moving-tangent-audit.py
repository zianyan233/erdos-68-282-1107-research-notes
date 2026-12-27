"""独立：由射影关系和配方平方复算，不调用参数搜索。"""
import json,math
from pathlib import Path
d=json.loads(Path('moving-tangent.json').read_text())
primes=set()
assert [r[0] for r in d['rows']]==[7,23,53,77,95,1967,2039]
out=['import LucasCheck','import MovingCone','import Finite',
'/-! 由 moving-tangent-audit.py 生成。 -/',
'namespace Erdos1107.Moving.Args','open LucasCheck','set_option maxRecDepth 8192',
'set_option maxHeartbeats 3000000','']
for p,(u,l) in sorted((int(k),v) for k,v in d['primes'].items()):
    assert p>=2 and math.prod(l)==p-1 and all(q in primes for q in l)
    assert pow(u,p-1,p)==1 and all(pow(u,(p-1)//q,p)!=1 for q in l)
    primes.add(p)
    if p<50: out.append(f'theorem pr{p} : Nat.Prime {p} := by decide')
    else:
        qs=''.join(f'pr{q},' for q in l)
        out.append(f'theorem pr{p} : Nat.Prime {p} :=\n  prime {p} {u} {p.bit_length()} {l} ⟨{qs}trivial⟩ (by decide +kernel)')

out+=['','def caseOK (m C H U K p x y z t old : ℕ) : Prop :=',
'  m<p ∧ 0<K ∧ 0<C ∧ 0<x ∧ 0<y ∧ 0<z ∧ 0<t ∧',
'  H^3 + m*K^3=C*U^3 ∧ H^3<m*K^3 ∧ H≠K ∧',
'  H^2*(x+y+z) + C^2*U^2*t = m*K^2*p ∧',
'  x+y+z+old*t≠m*p ∧ x^3+y^3+z^3+C^4*t^3=m*p^3',
'',
'theorem take {m C H U K p x y z t old : ℕ} (h : caseOK m C H U K p x y z t old) :',
'    SumOfRPowerful 3 (m*p^3) := by',
'  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,e⟩ := h',
'  exact Cone.original (Nat.full_of_le_full 3 _ (by decide : 3≤4) (full_pow C 4)) e']
forms=[]
for m,C,H,U,K,p,x,y,z,t,c,e,s,r in d['rows']:
    assert H**3+m*K**3==C*U**3 and H**3<m*K**3
    assert H!=K and min(c,C,K,x,y,z,t)>0 and p in primes and p>m
    old=C*C if m!=7 else 4
    assert x+y+z+old*t!=m*p
    assert H**2*(x+y+z)+C*C*U**2*t==m*K**2*p
    assert x**3+y**3+z**3+C**4*t**3==m*p**3
    assert (x+y)*r*H**2*K*U==e*r*(p*U-C*K*t)
    assert r*e*(y+z)==s*(x+y)
    A,B=-H**3,C*U**3
    disc=3*e*(4*B*(B*B-A*A)-3*e*(2*B-e)**2)
    assert disc>0 and (6*e*s-3*e*(2*B-e)*r)**2+disc*r*r==12*e*c*p
    vals=' '.join(map(str,[m,C,H,U,K,p,x,y,z,t,old]))
    out.extend([f'theorem data{m} : Nat.Prime {p} ∧ caseOK {vals} :=',
        f'  ⟨pr{p},by unfold caseOK; decide +kernel⟩',f'#print axioms data{m}',
        f'theorem original{m} : SumOfRPowerful 3 ({m}*{p}^3) := take data{m}.2',f'#print axioms original{m}'])
    print('exact',m,p,'old residual',x+y+z+old*t-m*p,'height(K)',K)
    forms.append(f'  · exact ⟨by rw [exact_10000 _ (by decide)]; decide, {p}, data{m}.1, by decide, original{m}⟩')
out.extend(['','theorem seven : ∀ m ∈ [7,23,53,77,95,1967,2039], ¬ SumOfRPowerful 3 m ∧ ∃ p : ℕ, Nat.Prime p ∧ m < p ∧',
    '    SumOfRPowerful 3 (m*p^3) := by',
    '  intro m hm','  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm',
    '  rcases hm with '+'|'.join('rfl' for _ in forms),*forms,'#print axioms seven',
    'end Erdos1107.Moving.Args'])
Path('MovingExamples.lean').write_text('\n'.join(out)+'\n')
print('checked all tangents, two projection ratios, cubic identities and prime certificates:',len(primes))
