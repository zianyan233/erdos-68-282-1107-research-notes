import WeaveNode
namespace E68.Crown.Patch
open Finset Polynomial
noncomputable section
set_option maxHeartbeats 1500000
variable {p : ℕ} [Fact p.Prime] {g h i n : ℕ}

theorem entry (a : ℕ) :
    base p i a = base p i 0 * ((chain p 0 a).eval (↑i))⁻¹ := by
  have hh := mult p i 0 a
  rw [Nat.zero_add] at hh
  rw [base,base,←hh,mul_inv]

theorem scaled (j : Ix g h) :
    value p i j = base p i 0 ^ 3 * ((node p j).eval (↑i))⁻¹ := by
  rw [value,entry,entry (idx j).2.1,entry (idx j).2.2,node,
    eval_mul,eval_mul,mul_inv,mul_inv]
  ring

theorem enough (hn : i+g+1+h+1 < n) (hp : n ≤ p) (j : Ix g h) :
    value p i j ≠ 0 := by
  apply mul_ne_zero
  · apply mul_ne_zero <;> apply units <;>
      rcases j with ⟨u,v,w⟩|⟨u,v,w⟩ <;> simp only [idx] <;> omega
  apply units
  rcases j with ⟨u,v,w⟩|⟨u,v,w⟩ <;> simp only [idx] <;> omega

theorem marked_base {a : Ix g h} {B : ℕ}
    (hn : i+g+1+h+1 < n) (hp : n ≤ p)
    (hc : i ∉ wall (node p) a n B)
    (hP : ∀ j, a ≠ j → (node p a).natDegree ≠ (node p j).natDegree) :
    marker univ (value p i) B a := by
  have hz : base p i 0 ≠ 0 := units p (by omega)
  intro j hj he t ht ht0 heq
  rw [scaled,scaled,mul_pow,mul_pow (base p i 0^3)] at heq
  exact free (by omega) hc hP j hj he t ht ht0
    (mul_left_cancel₀ (pow_ne_zero t (pow_ne_zero 3 hz)) heq)

#print axioms scaled
#print axioms marked_base
end
end E68.Crown.Patch
