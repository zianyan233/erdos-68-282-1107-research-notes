import PartRect

namespace E68.Part
open Finset Filter
noncomputable section
set_option maxHeartbeats 1250000

def tilt (r : ℝ) (i : ℕ) : ℝ := 2*(r^i / i.factorial)
def bound (p q : ℚ) (r : ℝ) := (|(p:ℝ)|+|(q:ℝ)|) * Real.exp (∑' i, tilt r i)

theorem tilt_pos {r : ℝ} (hr : 0 ≤ r) (i : ℕ) : 0 ≤ tilt r i := by
  unfold tilt;positivity

theorem tilt_upper {r : ℝ} (hr : 0 ≤ r) (I : Finset ℕ) (p q : ℚ) :
    r^(total I)*|(term p q I:ℝ)| ≤ (|(p:ℝ)|+|(q:ℝ)|) * ∏ i ∈ I, tilt r i := by
  have hx : (I.card:ℝ) ≤ 2^I.card := by
    exact_mod_cast (Nat.lt_two_pow_self (n:=I.card)).le
  have hy : (1:ℝ) ≤ 2^I.card := one_le_pow₀ (by norm_num)
  have ht : |(p:ℝ)+(q:ℝ)*I.card| ≤ (|(p:ℝ)|+|(q:ℝ)|)*2^I.card := by
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) I.card),add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) hy)
      (mul_le_mul_of_nonneg_left hx (by positivity))
  have hw : 0 ≤ (w I:ℝ) := by exact_mod_cast (wpos I).le
  have he : (∏ i ∈ I,tilt r i) = 2^I.card * r^(total I) * w I := by
    unfold tilt total w
    rw [prod_mul_distrib,prod_const,prod_div_distrib,prod_pow_eq_pow_sum,
      Rat.cast_prod]
    push_cast;rw [prod_div_distrib,prod_const_one];ring
  rw [term,he]
  push_cast
  rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg hw]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht hw)
    (pow_nonneg hr _)).trans_eq (by ring)

theorem box_bound {r : ℝ} (hr : 1 ≤ r) (p q : ℚ) (s : Finset ℕ) {u : Finset (Finset ℕ)}
    (hu : u ⊆ s.powerset) {N : ℕ} (hn : ∀ I ∈ u, N ≤ total I) :
    r^N*|((∑ I ∈ u,term p q I:ℚ):ℝ)| ≤ bound p q r := by
  have hz : 0 ≤ r := by linarith
  have hs : Summable (tilt r) := (Real.summable_pow_div_factorial r).mul_left 2
  rw [Rat.cast_sum]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (pow_nonneg hz N)).trans
  rw [mul_sum]
  calc
    _ ≤ ∑ I ∈ u,(|(p:ℝ)|+|(q:ℝ)|) * ∏ i ∈ I, tilt r i := by
      apply sum_le_sum
      intro I hi
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr (hn I hi))
        (abs_nonneg _)).trans (tilt_upper hz I p q)
    _ ≤ _ := by
      rw [← mul_sum,bound]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans (sum_le_sum_of_subset_of_nonneg hu (fun I _ _ =>
        prod_nonneg (fun i _ => tilt_pos hz i)))
      rw [← prod_one_add]
      apply le_trans (Real.prod_one_add_le_exp_sum _ (tilt_pos hz))
      exact Real.exp_le_exp.mpr (hs.sum_le_tsum _ fun i _ => tilt_pos hz i)

theorem rect_diag {r : ℝ} (hr : 1 ≤ r) (N : ℕ) (p q : ℚ) :
    r^N*|(rect p q N:ℝ)-(diag p q (N+1):ℝ)| ≤ bound p q r := by
  rw [rect,diag_eq,← Rat.cast_sub,← sum_filter_add_sum_filter_not
    (Icc 2 (N+1)).powerset (fun I => total I ≤ N+1) (term p q),add_sub_cancel_left]
  apply box_bound hr _ _ _ (filter_subset _ _)
  intro I hi
  have := (mem_filter.mp hi).2
  omega

theorem col_bound {r : ℝ} (hr : 1 ≤ r) (N : ℕ) (p q : ℚ) :
    r^N*|(col p q N:ℝ)| ≤ bound p q r := by
  rw [col_eq (le_refl N)]
  exact box_bound hr _ _ _ (filter_subset _ _) fun I hi => (mem_filter.mp hi).2.ge

end
#print axioms box_bound
#print axioms rect_diag
#print axioms col_bound
end E68.Part
