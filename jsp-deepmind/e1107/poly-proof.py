"""不重搜 x；用日志中的命中下标重建并另作满数核证书。"""
import runpy,hashlib,math
G=runpy.run_path('polynomial-hit.py')
def data(L):
    A,j,C,bits,i,nb=map(int,L[:6])
    jj,b,F,S,w,B,cc,u,m,H=G['setup'](A,bits)
    assert jj==j and cc==C
    D0=G['nth'](m//(2*w*H*(F+S*(j+2))),6)
    z=243*B*(G['nth']((D0+1)//(A*C*C),3)//(243*B)+1+i)
    D=A*C*C*z**3-1
    y=D-1
    P=206+188*y+435*y*y+320*y**3+110*y**4
    t=(u*A*C*z**2*P//243-D**5)%(B*D**5)
    k=H*D
    v=(m-C*t**3-w*F*H*D**6)//(B*D**5)
    X=(2*v)**2+2*j*k*v-(j*k)**2
    Y=((2*j+1)*k)**2+2*(2*j+1)*k*v-(2*v)**2
    Z=((j+1)*k)**2-2*(j+1)*k*v-(2*v)**2
    def row(c,x):
        r=[x,1,1]
        for p in G['primes'](c):
            e=0
            while c%p==0:e+=1;c//=p
            while e in (1,2):
                assert r[0]%p==0
                r[0]//=p
                e+=3
            if e%3:r[e%3]*=p;e-=3+e%3
            r[0]*=p**(e//3)
        assert c==1
        return r
    rows=[row(w*(b+1),X),row(w,Y),row(w*b,Z),row(C,t)]
    rows[-1][2]*=H
    n=H**5*A*u**3
    vals=[a**3*c**4*d**5 for a,c,d in rows]
    assert n.bit_length()==nb and n==sum(vals) and min(vals)>0
    assert hashlib.sha256(''.join(format(j,'x')+';' for j in [n]+vals).encode('ascii')).hexdigest()==L[-1]
    assert 31*H**5<m**3<33*H**5
    return A,u,H,rows
with open('polynomial-hit.log') as f:
    rows=[data(l.split()) for l in f if not l.startswith('#')]
assert len(rows)==45
with open('PolynomialExamples.lean','w') as f:
    f.write('''import Finite
/-! 45 个原始漏点作系数。不依赖多项式模的解析证据。由 poly-proof.py 生成。 -/
namespace Erdos1107.Flex.Horner
open Nat
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

abbrev V := ℕ × ℕ × ℕ
structure Sample where
  A : ℕ
  u : ℕ
  H : ℕ
  L : List V

def Sample.ok (s : Sample) : Bool :=
  decide (0<s.H ∧ 31*s.H^5 < (s.A*s.u^3)^3 ∧ (s.A*s.u^3)^3 < 33*s.H^5 ∧
          s.L.length=4 ∧ (s.L.map fullValue).sum=s.H^5*s.A*s.u^3) &&
    s.L.all (fun v => decide (0<fullValue v))

theorem verify {s : Sample} (hs : s.ok) : SumOfRPowerful 3 (s.H^5*s.A*s.u^3) := by
  unfold Sample.ok at hs
  obtain ⟨hd,_⟩ := Bool.and_eq_true _ _ |>.mp hs
  obtain ⟨_,_,_,hl,he⟩ := of_decide_eq_true hd
  refine ⟨s.L.map fullValue,by simp [hl],?_,he⟩
  intro x hx
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
  exact full_mul (full_mul (full_pow _ 3)
    (full_of_le_full 3 _ (by decide : 3≤4) (full_pow _ 4)))
    (full_of_le_full 3 _ (by decide : 3≤5) (full_pow _ 5))

def samples : List Sample := [
''')
    f.write(',\n'.join("  ⟨%d,%s,%s,[%s]⟩"%(A,hex(u),hex(H),
        ','.join('('+','.join(hex(v) for v in t)+')' for t in L)) for A,u,H,L in rows))
    f.write(''']

theorem every : samples.all Sample.ok = true := by decide +kernel
theorem indexes : samples.map Sample.A = gaps3 := by decide +kernel

theorem all_gaps (A : ℕ) (h : A ∈ gaps3) :
    ¬ SumOfRPowerful 3 A ∧ ∃ H u : ℕ, 0<H ∧ 31*H^5 < (A*u^3)^3 ∧
      (A*u^3)^3 < 33*H^5 ∧ SumOfRPowerful 3 (H^5*A*u^3) := by
  have ha : ∀ a ∈ gaps3, a ≤ 10000 := by decide +kernel
  refine ⟨fun he => (exact_10000 A (ha A h)).mp he h,?_⟩
  rw [← indexes] at h
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
  have hv := List.all_eq_true.mp every s hs
  have he := verify hv
  unfold Sample.ok at hv
  obtain ⟨hd,_⟩ := Bool.and_eq_true _ _ |>.mp hv
  obtain ⟨h1,h2,h3,_,_⟩ := of_decide_eq_true hd
  exact ⟨s.H,s.u,h1,h2,h3,he⟩

#print axioms every
#print axioms indexes
#print axioms verify
#print axioms all_gaps
end Erdos1107.Flex.Horner
''')
print('按日志重建并核对全部哈希：',len(rows))
