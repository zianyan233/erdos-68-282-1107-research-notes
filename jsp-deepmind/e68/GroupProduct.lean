import GroupSelect
namespace E68.Grouped
open Finset
noncomputable section
set_option maxHeartbeats 1050000

variable {d : ℕ → ℕ} {I : Finset ℕ} {M i : ℕ} {j : Idx}

theorem circle_prod (hd : 0 < d i) : (Real.exp (-(level d i)))^(d i) =
    (i.factorial:ℝ)⁻¹ := by
  rw [← Real.exp_nat_mul,mul_neg,level,mul_div_cancel₀ _ (show (d i:ℝ) ≠ 0 by positivity),
    Real.exp_neg,Real.exp_log (by positivity)]

theorem nodes_vol (hd : ∀ i ∈ I, 0 < d i) :
    vol sizeH (node d) (nodes d I) = (∏ i ∈ I, (i.factorial:ℝ))⁻¹ := by
  rw [vol,nodes,prod_sigma,← prod_inv_distrib]
  apply prod_congr rfl
  intro i hi
  simp only [node_size,prod_const,card_range]
  exact circle_prod (hd i hi)

theorem price (hd : ∀ i ∈ I, 0 < d i) (hj : j ∈ nodes d I) (M : ℕ) :
    fee I d M j = M * Real.exp (level d j.1) / (∏ i ∈ I, (i.factorial:ℝ))^2 := by
  have h1 := nodes_vol hd
  have h2 := h1
  rw [vol,← mul_prod_erase _ _ hj, node_size,Real.exp_neg] at h2
  have he : vol sizeH (node d) ((nodes d I).erase j) =
      Real.exp (level d j.1) * (∏ i ∈ I, (i.factorial:ℝ))⁻¹ := by
    rw [← h2,← mul_assoc,mul_inv_cancel₀ (Real.exp_pos _).ne',one_mul]
    rfl
  rw [fee,h1,he,div_eq_mul_inv,← inv_pow]
  ring

#print axioms price
end
end E68.Grouped
