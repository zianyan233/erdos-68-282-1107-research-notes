import SparseMod
import Tail

namespace E68.Sparse
open Nat Finset E68.Hyper
noncomputable section

def a (n : ℕ) : ℝ := 1 / ((n+2).factorial - 1 : ℝ)
lemma aeq (n : ℕ) : a n = 1 / (d (n+2) : ℝ) := by
  unfold a d
  rw [Nat.cast_sub (Nat.factorial_pos _),Nat.cast_one]

lemma scaled (m n : ℕ) :
    (old m n:ℝ) ≤ (large m:ℝ)*a n ∧ (large m:ℝ)*a n ≤ (old m n:ℝ)+1 := by
  have hd := dpos (by omega : 2 ≤ n+2)
  have hdr : (0:ℝ) < d (n+2) := by exact_mod_cast hd
  rw [aeq,← mul_div_assoc,mul_one,le_div_iff₀ hdr,div_le_iff₀ hdr]
  unfold old
  constructor
  · exact_mod_cast Nat.div_mul_le_self _ _
  · have hl : large m < (large m / d (n+2) + 1) * d (n+2) :=
      (Nat.div_lt_iff_lt_mul hd).mp (by omega)
    exact_mod_cast hl.le

lemma finiteErr (m : ℕ) :
    (F m:ℝ) ≤ (large m:ℝ) * ∑ n ∈ range (m+1), a n ∧
    (large m:ℝ) * ∑ n ∈ range (m+1), a n ≤ (F m:ℝ)+m := by
  have h : ∀ u : ℕ, ∑ n ∈ range (u+1), (large m:ℝ) * a n ≤
      (∑ n ∈ range (u+1), (old m n:ℝ)) + u := by
    intro u
    induction u with
    | zero => norm_num [old,a,d]
    | succ u ih =>
      rw [sum_range_succ _ (u+1), sum_range_succ (fun n => (old m n:ℝ)) (u+1),Nat.cast_succ]
      linarith [(scaled m (u+1)).2]
  unfold F
  rw [Finset.mul_sum, Nat.cast_sum]
  exact ⟨Finset.sum_le_sum (fun i _ => (scaled m i).1), h m⟩

lemma tailD (m : ℕ) (hm : 1 ≤ m) (n : ℕ) :
    3 * large m * 2^n ≤ d (n + (m+1)+2) := by
  induction n with
  | zero =>
    rw [pow_zero, mul_one, zero_add, show m+1+2 = m+2+1 by omega]
    unfold large d
    rw [Nat.factorial_succ (m+2)]
    have hl := Nat.mul_le_mul_right (m+2).factorial (by omega : 4 ≤ m+2+1)
    have := Nat.factorial_pos (m+2)
    omega
  | succ n ih =>
    rw [pow_succ,←mul_assoc, show n.succ + (m+1)+2 = n + (m+1)+2+1 by omega]
    unfold d at *
    rw [Nat.factorial_succ (n + (m+1)+2)]
    have hl := Nat.mul_le_mul_right (n+(m+1)+2).factorial
      (by omega : 2 ≤ n+(m+1)+2+1)
    have := Nat.factorial_pos (n+(m+1)+2)
    omega

lemma tailErr (m : ℕ) (hm : 1 ≤ m) :
    0 ≤ (large m:ℝ) * ∑' n, a (n+(m+1)) ∧
    (large m:ℝ) * ∑' n, a (n+(m+1)) < 1 := by
  constructor
  · apply mul_nonneg (by positivity)
    exact tsum_nonneg fun n => by rw [aeq]; positivity
  rw [← tsum_mul_left]
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hs : Summable (fun n => a (n+(m+1))) :=
    (summable_nat_add_iff (m+1)).mpr (show Summable a from originalSummable)
  apply lt_of_le_of_lt (Summable.tsum_le_tsum _
    (hs.mul_left (large m:ℝ)) (hg.mul_left (1/3:ℝ)))
  · rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
    norm_num
  · intro n
    have hd : (0:ℝ) < d (n+(m+1)+2) := by
      exact_mod_cast dpos (by omega : 2 ≤ n+(m+1)+2)
    have hh : (3:ℝ) * large m * 2^n ≤ d (n+(m+1)+2) := by exact_mod_cast tailD m hm n
    rw [aeq,div_pow,one_pow]
    field_simp
    nlinarith

theorem error (m : ℕ) (hm : 1 ≤ m) :
    (F m:ℝ) ≤ (large m:ℝ)*S ∧ (large m:ℝ)*S < (F m:ℝ)+m+1 := by
  have h : S = (∑ n ∈ range (m+1), a n) + ∑' n, a (n+(m+1)) :=
    ((show Summable a from originalSummable).sum_add_tsum_nat_add _).symm
  rw [h,mul_add]
  constructor <;> linarith [(finiteErr m).1,(finiteErr m).2,(tailErr m hm).1,(tailErr m hm).2]

#print axioms error
end
end E68.Sparse
