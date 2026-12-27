import MeshTerm
/-! 将一个字母同时投到同块相邻两个 elementary 坐标。允许重复利用同一对。 -/
namespace E68.Mesh
open Polynomial Finset
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]

structure Rule (α : Type) where
  lo : ℕ → α
  hi : ℕ → α
  idx : α → ℕ
  step : ∀ i, idx (hi i) = idx (lo i) + 1

namespace Rule
variable (g : Rule α) (M : ℕ)

def arm (i : ℕ) (u : α) : R :=
  (if u = g.hi i then edge i else 0) - (if u = g.lo i then edge i else 0)

def port (u : α) : R := ∑ i ∈ range (M+1), g.arm i u

theorem level (u : α) : (g.port M u).eval 1 = 0 := by
  simp [port,arm,edge,eval_finsetSum,apply_ite (eval (1:ℚ))]

theorem cap (u : α) (b : ℕ)
    (hb : ∀ i ≤ M, u = g.hi i ∨ u = g.lo i → i+1 ≤ b) :
    (g.port M u).natDegree ≤ b := by
  have he (i : ℕ) : (edge i).natDegree ≤ i+1 := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow]
    exact Nat.add_le_add_left (natDegree_sub_le _ _ |>.trans (by simp)) _
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hl := Nat.le_of_lt_succ (mem_range.mp hi)
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · split
    · exact (he i).trans (hb i hl (.inl (by assumption)))
    · simp
  · split
    · exact (he i).trans (hb i hl (.inr (by assumption)))
    · simp

theorem floor (u : α) (b : ℕ)
    (hb : ∀ i ≤ M, u = g.hi i ∨ u = g.lo i → b ≤ i) :
    (X:R)^b ∣ g.port M u := by
  refine dvd_sum fun i hi => ?_
  have hl := Nat.le_of_lt_succ (mem_range.mp hi)
  have he : b ≤ i → (X:R)^b ∣ edge i := fun h =>
    dvd_mul_of_dvd_left (pow_dvd_pow _ h) _
  refine dvd_sub ?_ ?_
  · split
    · exact he (hb i hl (.inl (by assumption)))
    · exact dvd_zero _
  · split
    · exact he (hb i hl (.inr (by assumption)))
    · exact dvd_zero _

variable [Fintype α]

theorem conserve (block : α → β) (bb : ∀ i, block (g.hi i) = block (g.lo i))
    (b : β) : (∑ u, if block u = b then g.port M u else 0) = 0 := by
  simp_rw [port,← sum_filter]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  simp [arm,sum_sub_distrib,bb]

theorem total : (∑ u, (g.idx u : R) * g.port M u) = 1 - X^(M+1) := by
  simp_rw [port,mul_sum]
  rw [sum_comm,← sum_edge]
  refine sum_congr rfl fun i _ => ?_
  simp [arm,mul_sub,sum_sub_distrib,mul_ite,g.step,add_mul]

#print axioms cap
#print axioms floor
#print axioms conserve
#print axioms total
end Rule
end
end E68.Mesh
