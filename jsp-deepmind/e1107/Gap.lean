import Sparse
import Mathlib.Order.Interval.Finset.Nat
namespace Erdos1107.Cost
open Nat Finset

theorem upper_gap {r t j : ℕ} (hr : 0<r) (he : r+j=500*t) (ht : j+3 ≤ t) :
    ∃ n, (top r+1)/2 ≤ n ∧ n ≤ top r ∧ ¬ SumOfRPowerful r n := by
  classical
  have h : (61/10:ℚ)^r < (top r : ℚ)+1 := by
    rw [div_pow,div_lt_iff₀ (by positivity)]
    have u : 61^r < (top r+1)*10^r :=
      (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0<10))).mp
        (Nat.lt_succ_self (top r))
    exact_mod_cast u
  have k : (16:ℚ)*3^j ≤ 3^t := by
    calc
      _ ≤ 3^3*(3:ℚ)^j := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ _ := by
        rw [← pow_add,add_comm 3 j]
        exact pow_le_pow_right₀ (by norm_num) ht
  have s := (mul_le_mul_of_nonneg_left k (Nat.cast_nonneg (α:=ℚ) (hits r).card)).trans
    (sparse hr he)
  have small : ((hits r).card:ℚ)*2 < (top r:ℚ)+1 := by
    apply lt_of_le_of_lt _ h
    apply le_of_mul_le_mul_left _ (show (0:ℚ)<8*3^j by positivity)
    rw [show 8*(3:ℚ)^j*((hits r).card*2)=(hits r).card*(16*3^j:ℚ) by ring]
    exact s
  by_contra! bad
  have all : Icc ((top r+1)/2) (top r) ⊆ hits r := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hu),bad n hl hu⟩
  have large := card_le_card all
  rw [Nat.card_Icc] at large
  have sm : (hits r).card*2 < top r+1 := by exact_mod_cast small
  omega

theorem gap_every_large_r (r : ℕ) (hr : 250501 ≤ r) :
    ∃ n, (top r+1)/2 ≤ n ∧ n ≤ top r ∧ ¬ SumOfRPowerful r n := by
  exact upper_gap (t:=(r+499)/500) (j:=500*((r+499)/500)-r) (by omega) (by omega) (by omega)

theorem gap_every_block (t : ℕ) (ht : 3 ≤ t) :
    ∃ n, (top (500*t)+1)/2 ≤ n ∧ n ≤ top (500*t) ∧ ¬ SumOfRPowerful (500*t) n :=
  upper_gap (j:=0) (t:=t) (by omega) rfl (by omega)

#print axioms gap_every_large_r
#print axioms gap_every_block
end Erdos1107.Cost
