import NormQuarter

namespace E68.Normalize
open Polynomial Finset
set_option maxHeartbeats 1150000

theorem eval_rep (P : ℤ[X]) (s : ℤ) :
    P.eval s = ∑ i ∈ range (P.natDegree+1), P.coeff i * s ^ i := by
  conv => lhs; rw [P.as_sum_range_C_mul_X_pow]
  rw [eval_finsetSum]
  simp only [eval_mul,eval_C,eval_pow,eval_X]

theorem eval_hi {P : ℤ[X]} {s : ℤ} (hs : 1 ≤ s) :
    |P.eval s| ≤ len P * s ^ P.natDegree := by
  rw [eval_rep,len,Finset.sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro i hi
  have hs0 : 0 ≤ s := by omega
  rw [abs_mul,abs_pow,abs_of_nonneg hs0]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (Nat.le_of_lt_succ (mem_range.mp hi)))
    (abs_nonneg _)

theorem eval_lo {P : ℤ[X]} {s : ℤ} (hne : P ≠ 0) (hs : 1 ≤ s) (h : 2*len P ≤ s) :
    s ^ P.natDegree ≤ 2 * |P.eval s| := by
  let m := P.natDegree
  let R := ∑ i ∈ range m, P.coeff i * s ^ i
  have hs0 : 0 < s := by omega
  have hl : s * |R| ≤ len P * s ^ m := by
    have hb : (∑ i ∈ range m, |P.coeff i|) ≤ len P := by
      rw [len,sum_range_succ]
      exact le_add_of_nonneg_right (abs_nonneg _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (show 0 ≤ s ^ m by positivity))
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hs0.le).trans ?_
    rw [Finset.mul_sum,Finset.sum_mul]
    apply sum_le_sum
    intro i hi
    rw [abs_mul,abs_pow,abs_of_nonneg hs0.le,mul_left_comm,← pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (mem_range.mp hi)) (abs_nonneg _)
  have hb : 2 * |R| ≤ s ^ m := by
    apply le_of_mul_le_mul_left _ hs0
    calc
      _ = 2 * (s * |R|) := by ring
      _ ≤ 2 * (len P * s ^ m) := by gcongr
      _ = 2 * len P * s ^ m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
  have hx : P.eval s - R = P.leadingCoeff * s ^ m := by
    rw [eval_rep,sum_range_succ,add_sub_cancel_left];rfl
  have hz : 1 ≤ |P.leadingCoeff| := by
    have := abs_pos.mpr (leadingCoeff_ne_zero.mpr hne)
    omega
  have hh : s ^ m ≤ |P.eval s| + |R| := by
    apply le_trans _ (abs_sub _ _)
    rw [hx,abs_mul,abs_pow,abs_of_nonneg hs0.le]
    exact le_mul_of_one_le_left (by positivity) hz
  change s^m ≤ _
  omega

/-- 固定多项式对：分母最高可至 s^(t/4)，误差不能小于等于 s^(-4t/5)。
用整数交叉乘表达，避免端点舍入与实数除法。 -/
theorem small_denominator {U V : ℤ[X]} {μ : ℕ}
    (h0 : U.coeff 0 = 0) (h1 : V.coeff 0 ≠ 0)
    (hdu : U.natDegree = μ) (hdv : V.natDegree = μ) (hμ : 0 < μ) :
    ∃ s₀ : ℤ, ∀ s : ℤ, s₀ ≤ s → ∀ t : ℕ, 300*μ^2 ≤ t → ∀ a b : ℤ,
      b ≠ 0 → |b| ≤ s ^ (t/4+1) →
      s ^ (t/4+1) * |V.eval s| ^ t < s ^ (4*t/5) * |a * V.eval s ^ t - b * U.eval s ^ t| := by
  let T := (len U).toNat + (len V).toNat + 2
  have hU : len U ≤ T := by dsimp only [T];omega
  have hV : len V ≤ T := by dsimp only [T];omega
  have hT : 2 ≤ T := by dsimp only [T];omega
  refine ⟨max (2*(T:ℤ)) (threshold μ (100*μ) T T ^ 20 + 1),?_⟩
  intro s hs t ht a b hb hB
  have hs0 : 1 ≤ s := by omega
  have hpair (P : ℤ[X]) (hd : P.natDegree = μ) (hp : len P ≤ T) :
      |P.eval s| ≤ T * s ^ μ ∧ s ^ μ ≤ T * |P.eval s| := by
    have hne : P ≠ 0 := by intro he;rw [he,natDegree_zero] at hd;omega
    rw [←hd]
    have hp0 : 0 ≤ s := by omega
    refine ⟨(eval_hi hs0).trans (mul_le_mul_of_nonneg_right hp (by positivity)),
      (eval_lo hne hs0 (by omega)).trans (mul_le_mul_of_nonneg_right (by omega) (abs_nonneg _))⟩
  obtain ⟨hu,hlu⟩ := hpair U hdu hU
  obtain ⟨hv,hlv⟩ := hpair V hdv hV
  exact quarter h0 h1 hdu hdv hμ hU hV (by omega) (by omega) (by omega) hu hv hlu hlv ht hb hB

#print axioms eval_lo
#print axioms small_denominator
end E68.Normalize
