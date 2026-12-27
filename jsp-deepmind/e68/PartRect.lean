import PartDiagonal
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

namespace E68.Part
open Finset Filter
noncomputable section
set_option maxHeartbeats 1300000

def reci (i : ℕ) : ℝ := 1/((i+2).factorial-1:ℝ)
def normF (N : ℕ) : ℝ := ∏ i ∈ range N, (1+reci i)
def rect (p q : ℚ) (N : ℕ) := ∑ I ∈ (Icc 2 (N+1)).powerset, term p q I

theorem fac_big (n : ℕ) : 1 < ((n+2).factorial:ℝ) := by
  exact_mod_cast lt_of_lt_of_le (by omega : 1 < n+2) (Nat.self_le_factorial _)

theorem reci_nn (i : ℕ) : 0 ≤ reci i :=
  one_div_nonneg.mpr (sub_nonneg.mpr (fac_big i).le)

theorem norm_bound (N : ℕ) : 1 ≤ normF N ∧ normF N ≤ Real.exp Hyper.S := by
  constructor
  · exact one_le_prod₀ (fun i _ => le_add_of_nonneg_right (reci_nn i))
  · apply le_trans (Real.prod_one_add_le_exp_sum (range N) reci_nn)
    exact Real.exp_le_exp.mpr (Hyper.originalSummable.sum_le_tsum _ fun i _ => reci_nn i)

theorem rect_rec (p q : ℚ) (N : ℕ) :
    rect p q (N+1) = rect p q N - 1/((N+2).factorial:ℚ)*rect (p+q) q N := by
  have he : Icc 2 (N+1+1) = insert (N+2) (Icc 2 (N+1)) := by ext i; simp;omega
  rw [rect,rect,rect,he,sum_powerset_insert (by simp),sub_eq_add_neg,← neg_mul,mul_sum]
  congr 1
  apply sum_congr rfl
  intro I hi
  have hh : N+2 ∉ I := notMem_mono (mem_powerset.mp hi) (by simp)
  rw [term,term,card_insert_of_notMem hh,w,w,prod_insert hh,pow_succ]
  push_cast
  ring

theorem rect_norm (p q : ℚ) (N : ℕ) :
    normF N * (rect p q N:ℝ) = (p:ℝ) - q*(∑ i ∈ range N, reci i) := by
  induction N generalizing p with
  | zero =>
    simp [normF,rect,term,w]
  | succ N ih =>
    have hn : normF (N+1) = normF N * (1+reci N) := prod_range_succ _ _
    have h1 : 0 < ((N+2).factorial:ℝ)-1 := sub_pos.mpr (fac_big N)
    rw [rect_rec,hn,sum_range_succ]
    push_cast
    rw [mul_comm (normF N),mul_assoc,mul_sub,mul_left_comm _ (1/((N+2).factorial:ℝ)),
       ih,ih,Rat.cast_add,reci]
    field_simp
    ring

end
#print axioms norm_bound
#print axioms rect_norm
end E68.Part
