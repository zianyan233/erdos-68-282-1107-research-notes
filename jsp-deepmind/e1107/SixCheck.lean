import SixRow

namespace Erdos1107.Flex.Chart
open Nat

structure Pack where
  m : ℕ
  d : ℕ
  l : ℕ
  x : Row
  y : Row
  z : Row
  u : Row

def Pack.f (p : Pack) (i : ℕ) := p.x.coeff i+p.y.coeff i+p.z.coeff i+p.u.coeff i

def Pack.ok (p : Pack) : Bool :=
  decide (0<p.d ∧ p.x.ok p.d p.l ∧ p.y.ok p.d p.l ∧ p.z.ok p.d p.l ∧ p.u.ok p.d p.l ∧
    p.f 0=p.m ∧ p.f 1=0 ∧ p.f 2=0 ∧ p.f 3=0 ∧ p.f 4=0 ∧ p.f 5=0 ∧ p.f 6=0)

lemma grid {d H : ℕ} (hd : 0<d) (hb : d≤H) (l : ℕ) :
    ∃ t, l*H≤d*t ∧ d*t≤(l+1)*H := by
  refine ⟨(l+1)*H/d,?_,Nat.mul_div_le _ _⟩
  have h := Nat.div_add_mod ((l+1)*H) d
  have hr := Nat.mod_lt ((l+1)*H) hd
  rw [add_mul,one_mul] at h hr ⊢
  omega

theorem Pack.certificate (p : Pack) (hp : p.ok) {H : ℕ} (hb : p.d≤H) :
    PositiveFour (p.m*H^6) := by
  unfold ok at hp
  obtain ⟨hd,hx,hy,hz,hu,h0,h1,h2,h3,h4,h5,h6⟩ := of_decide_eq_true hp
  obtain ⟨t,hl,hr⟩ := grid hd hb p.l
  have hH := hd.trans_le hb
  obtain ⟨px,fx,ex⟩ := p.x.checked hx hd hH hl hr
  obtain ⟨py,fy,ey⟩ := p.y.checked hy hd hH hl hr
  obtain ⟨pz,fz,ez⟩ := p.z.checked hz hd hH hl hr
  obtain ⟨pu,fu,eu⟩ := p.u.checked hu hd hH hl hr
  refine ⟨_,_,_,_,px,py,pz,pu,fx,fy,fz,fu,?_⟩
  apply Int.ofNat_inj.mp
  push_cast
  rw [ex,ey,ez,eu,Row.expand,Row.expand,Row.expand,Row.expand,eval_add,eval_add,eval_add]
  change eval6 p.f H t=(p.m:ℤ)*H^6
  simp [eval6,h0,h1,h2,h3,h4,h5,h6]

def checked (d : ℕ) (p : Pack) := p.ok && decide (p.d≤d)

theorem covered {ps : List Pack} {m d H : ℕ} (hc : ps.all (checked d))
    (hm : m ∈ ps.map Pack.m) (hH : d≤H) : PositiveFour (m*H^6) := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
  have he := List.all_eq_true.mp hc p hp
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at he
  exact p.certificate he.1 (he.2.trans hH)

#print axioms grid
#print axioms Pack.certificate
#print axioms covered
end Erdos1107.Flex.Chart
