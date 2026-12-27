import SharedRule

/-! 可通用的无小素限制提升。 -/
namespace Erdos1107.Shared
open Nat Quadrature

variable {r : ℕ}

def Rule.bound (c : Rule r) := c.D*c.C^r*(cap r (c.D*c.C)^2)^(2*r+1)

lemma Rule.budget (c : Rule r) {m Q : ℕ} (hr : 0<r)
    (h : Q ≤ cap r (c.D*c.C)^2*m) :
    scale c.D c.C r m*Q^(2*r+1) ≤ c.bound*m^(3*r) := by
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)).trans_eq ?_
  rw [mul_pow,show 3*r=r-1+(2*r+1) by omega,pow_add m]
  unfold scale bound
  ring

theorem Rule.positive (c : Rule r) {m H : ℕ} (hr : 0<r) (hm : 0<m)
    (hH : c.bound*m^(3*r)<H) :
    ∃ s : List ℕ, s.length≤r+1 ∧ (∀ x ∈ s, 0<x ∧ Full r x) ∧
      s.sum=m*H^(r+1) := by
  obtain ⟨a,b,L,ha,hb,hl,hf,he,hc,hq⟩ := split hr (Nat.mul_pos c.pd c.pc) hm
  rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left] at hc
  have hB : (scale c.D c.C r m).Coprime (L*b) :=
    (hc.1.1.mul_left (hc.1.2.pow_left _)).mul_left (hc.2.pow_left _)
  obtain ⟨w,u,hw,hu,ht,rfl⟩ :=
    split_target (Nat.mul_pos hl hb) hB ((c.budget hr hq).trans_lt hH)
  exact c.make hr hm ha hb hl hu hw hf he rfl ht

theorem Rule.original (c : Rule r) {m H : ℕ} (hr : 0<r) (hm : 0<m)
    (hH : c.bound*m^(3*r)<H) :
    SumOfRPowerful r (m*H^(r+1)) := by
  obtain ⟨s,hl,hf,he⟩ := c.positive hr hm hH
  exact ⟨s,hl,fun x hx => (hf x hx).2,he⟩

#print axioms Rule.budget
#print axioms Rule.positive
#print axioms Rule.original
end Erdos1107.Shared
