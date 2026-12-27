import PartRate

namespace E68.Part
open Finset
noncomputable section
set_option maxHeartbeats 6500000
set_option maxRecDepth 3000

theorem max_cost (l : ℕ) : C l < 6/7 := by
  by_cases hl : 11 ≤ l
  · apply lt_of_le_of_lt (bound_large hl)
    norm_num [startB,U,Nat.factorial,Finset.sum_range_succ]
  · interval_cases l <;> norm_num [C,cost,rate,Nat.factorial,Finset.sum_range_succ]

theorem compare_all {n l : ℕ} (hn : tri (l+1) ≤ n) :
    A n l ≤ 6/7 * A n (l+1) :=
  le_trans (compare hn) (mul_le_mul_of_nonneg_right (max_cost l).le (weight_nn n _ 1))

end
#print axioms max_cost
#print axioms compare_all
end E68.Part
