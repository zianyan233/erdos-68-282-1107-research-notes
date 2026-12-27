import SharedSplit

namespace Erdos1107.Shared
open Nat Quadrature

structure Node where
  c : ℕ
  l : ℕ
  h : ℕ

def Node.term (v : Node) (r X T : ℕ) := v.c*(v.l*X+v.h*T)^r
def Node.good (v : Node) (C : ℕ) := 0<v.l ∧ 0<v.c ∧ v.c ∣ C

structure Rule (r : ℕ) where
  D : ℕ
  C : ℕ
  rows : List Node
  pd : 0<D
  pc : 0<C
  length : rows.length<r
  valid : ∀ v ∈ rows, v.good C
  eqn : ∀ X T : ℕ, D*(X+T)^(r+1)=D*X^(r+1)+T*(rows.map (fun v => v.term r X T)).sum

def scale (D C r m : ℕ) := D*C^r*m^(r-1)

lemma Node.full {v : Node} {r C m Q u w : ℕ} (hv : v.good C) (hc : clean r Q w)
    (hm : 0<m) (hC : 0<C) (hq : 0<Q) (hu : 0<u) (hw : 0<w)
    (B : ℕ) : 0<m^r*C^r*w*v.term r (Q*u) (B*w) ∧
                Full r (m^r*C^r*w*v.term r (Q*u) (B*w)) := by
  obtain ⟨hl,hp,hd⟩ := hv
  unfold term
  constructor
  · positivity
  have hf : Full r (v.c*C^r) := by
    intro p h
    obtain ⟨pp,pd,_⟩ := mem_primeFactors.mp h
    have he : p ∣ C := (pp.dvd_mul.mp pd).elim (fun h => h.trans hd) pp.dvd_of_dvd_pow
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd he _) _
  rw [show m^r*C^r*w*(v.c*(v.l*(Q*u)+v.h*(B*w))^r)=
      m^r*(v.c*C^r)*(w*(v.l*(Q*u)+v.h*(B*w))^r) by ring]
  exact full_mul (full_mul (full_pow _ _) hf)
    (clean_term hc (fun _ _ h1 h2 => dvd_add (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left h1 _) _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h2 _) _)))

lemma sum_scaled (s : List Node) (F r X T : ℕ) :
    (s.map (fun v => F*v.term r X T)).sum=F*(s.map (fun v => v.term r X T)).sum := by
  induction s with
  | nil => simp
  | cons a s ih => simp only [List.map_cons,List.sum_cons,mul_add,ih]

variable {r : ℕ}

lemma Rule.combine (c : Rule r) (hr : 0<r) (m X w : ℕ) :
    m*X^(r+1)+(c.rows.map (fun v =>
      m^r*c.C^r*w*v.term r X (scale c.D c.C r m*w))).sum=
    m*(X+scale c.D c.C r m*w)^(r+1) := by
  rw [sum_scaled]
  let t := scale c.D c.C r m*w
  let Z := (c.rows.map (fun v => v.term r X t)).sum
  have he : m*t=c.D*(m^r*c.C^r*w) := by
    have h : m^r=m*m^(r-1) := by
      calc
        _ = m^(r-1+1) := by rw [Nat.sub_add_cancel hr]
        _ = _ := _root_.pow_succ' _ _
    unfold t scale
    rw [h]
    ring
  apply Nat.eq_of_mul_eq_mul_left c.pd
  calc
    _ = m*(c.D*X^(r+1))+c.D*(m^r*c.C^r*w)*Z := by unfold Z t;ring
    _ = m*(c.D*X^(r+1)+t*Z) := by rw [←he];ring
    _ = _ := by unfold Z;rw [←c.eqn];unfold t;ring

lemma Rule.make (c : Rule r) {m Q w u a b L : ℕ} (hr : 0<r) (hm : 0<m)
    (ha : 0<a) (hb : 0<b) (hl : 0<L) (hu : 0<u) (hw : 0<w)
    (hf : Full r a) (he : a+b=m*L) (hq : Q=L*b) (hc : clean r Q w) :
    ∃ s : List ℕ, s.length≤r+1 ∧ (∀ x ∈ s, 0<x ∧ Full r x) ∧
      s.sum=m*(scale c.D c.C r m*w+Q*u)^(r+1) := by
  obtain ⟨x,y,hx,hy,fx,fy,e⟩ := heads ha hb hl hu hf he
  have hp : 0<Q := hq.symm ▸ Nat.mul_pos hl hb
  let B := scale c.D c.C r m
  refine ⟨x::y::c.rows.map (fun v => m^r*c.C^r*w*v.term r (Q*u) (B*w)),?_,?_,?_⟩
  · simp only [List.length_cons,List.length_map];have := c.length;omega
  · intro z hz
    rcases List.mem_cons.mp hz with h|h
    · exact h.symm ▸ And.intro hx fx
    rcases List.mem_cons.mp h with h|h
    · exact h.symm ▸ And.intro hy fy
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    exact Node.full (c.valid v hv) hc hm c.pc hp hu hw B
  rw [List.sum_cons,List.sum_cons,←add_assoc,e,←hq,add_comm (scale _ _ _ _*w)]
  exact c.combine hr m _ w

#print axioms Node.full
#print axioms sum_scaled
#print axioms Rule.combine
#print axioms Rule.make
end Erdos1107.Shared
