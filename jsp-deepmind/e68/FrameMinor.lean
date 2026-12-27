import FrameMatrix
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace E68.Frame
open Matrix Finset
set_option maxHeartbeats 1400000

theorem replace {k : ℕ} {M : Mat k} (hM : M.det ≠ 0) {b : Fin (k+1) → ℤ}
    (hb : b ≠ 0) : ∃ i, (M.updateRow i b).det ≠ 0 := by
  by_contra! hu
  have h : M.transpose.cramer b = 0 := by
    funext i
    exact (cramer_transpose_apply M b i).trans (hu i)
  have hx := mulVec_cramer M.transpose b
  rw [h,mulVec_zero,det_transpose] at hx
  apply hb;funext i
  have hd : (0:ℤ) = M.det*b i := congrFun hx i
  exact (mul_eq_zero.mp hd.symm).resolve_left hM

noncomputable section
abbrev RealSq (k : ℕ) := Matrix (Fin k) (Fin k) ℝ

theorem rowbound {k : ℕ} (A : RealSq k) (h : Fin k → ℝ)
    (hh : ∀ i j, |A i j| ≤ h i) : |A.det| ≤ k.factorial * ∏ i, h i := by
  rw [←Matrix.det_transpose,det_apply']
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), ∏ i, h i := by
      apply sum_le_sum
      intro σ _
      rw [abs_mul,← Int.cast_abs,Equiv.Perm.sign_abs,Int.cast_one,one_mul,Finset.abs_prod]
      refine prod_le_prod₀ ?_ ?_
      · intro i _; exact abs_nonneg _
      intro i _
      exact hh i (σ i)
    _ = _ := by simp [Fintype.card_perm]

theorem inner_bound {k : ℕ} (A : RealSq (k+1)) (z : Fin (k+1)) (H B : ℝ)
    (hz : ∀ j : Fin k, |A z j.succ| ≤ B)
    (hh : ∀ i, i ≠ z → ∀ j : Fin k, |A i j.succ| ≤ H)
    (i : Fin (k+1)) (hi : i ≠ z) :
    |(A.submatrix i.succAbove Fin.succ).det| ≤ k.factorial * (B*H^(k-1)) := by
  obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq (Ne.symm hi)
  let h := fun j : Fin k => if j=l then B else H
  have hx : ∏ j, h j = B*H^(k-1) := by
    rw [←Finset.mul_prod_erase _ _ (mem_univ l)]
    have hy : ∏ j ∈ univ.erase l, h j = ∏ _j ∈ univ.erase l, H :=
      prod_congr rfl (fun j hj => by simp [h,(mem_erase.mp hj).1])
    rw [hy]
    simp [h,card_erase_of_mem]
  rw [←hx]
  apply rowbound
  intro a b
  rw [submatrix_apply]
  unfold h
  split
  · next he => rw [he,hl];exact hz b
  · next he =>
    apply hh _ _ b
    rw [←hl];exact fun ht => he (Fin.succAbove_right_injective ht)

theorem special_bound {k : ℕ} (A : RealSq (k+1)) (z : Fin (k+1)) (H B E L : ℝ)
    (hz : ∀ j : Fin k, |A z j.succ| ≤ B)
    (hh : ∀ i, i ≠ z → ∀ j : Fin k, |A i j.succ| ≤ H)
    (he : ∀ i, i ≠ z → |A i 0| ≤ E) (hl : |A z 0| ≤ L) :
    |A.det| ≤ L*(k.factorial*H^k) + k*(E*(k.factorial*(B*H^(k-1)))) := by
  rw [det_succ_column_zero]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  rw [←Finset.add_sum_erase _ _ (mem_univ z)]
  apply add_le_add
  · apply mul_le_mul hl _ (abs_nonneg _) ((abs_nonneg _).trans hl)
    have hp := rowbound (A.submatrix z.succAbove Fin.succ) (fun _ => H)
      (fun i j => hh _ (Fin.succAbove_ne _ i) j)
    simpa using hp
  · calc
      _ ≤ ∑ _i ∈ univ.erase z, E*(k.factorial*(B*H^(k-1))) := by
        apply sum_le_sum
        intro i hi
        have hne := (mem_erase.mp hi).1
        exact mul_le_mul (he i hne) (inner_bound A z H B hz hh i hne) (abs_nonneg _)
          ((abs_nonneg _).trans (he i hne))
      _ = _ := by simp [card_erase_of_mem]

#print axioms replace
#print axioms rowbound
#print axioms special_bound
end
end E68.Frame
