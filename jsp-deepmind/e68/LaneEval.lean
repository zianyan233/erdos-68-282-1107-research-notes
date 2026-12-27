import LaneTotal
namespace E68.Lane
open Finset PowerSeries E68.Vert Filter Topology
noncomputable section
set_option maxHeartbeats 1400000
variable {F G : Ser} {x y : ℝ}

theorem value.mul (h : value F x) (h' : value G y) :
    value (F*G) (x*y) := by
  unfold value at *
  have h1 := h.summable.norm
  have h2 := h'.summable.norm
  have he := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h1 h2
  rw [h.tsum_eq,h'.tsum_eq] at he
  rw [he]
  simp_rw [coeff_mul]
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm h1 h2).of_norm.hasSum

theorem value.pow (h : value F x) (n : ℕ) : value (F^n) (x^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,value]
    simp_rw [coeff_one]
    exact hasSum_ite_eq 0 1
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul h

theorem value.scaled (h : value F x) (r : ℝ) : value (C r*F) (r*x) := by
  unfold value
  simp_rw [coeff_C_mul]
  exact HasSum.mul_left _ h

theorem value.add (h : value F x) (h' : value G y) : value (F+G) (x+y) := by
  unfold value
  simp_rw [map_add]
  exact HasSum.add h h'

theorem value.sums {ι : Type} (s : Finset ι) {g : ι → Ser} {r : ι → ℝ}
    (h : ∀ i ∈ s, value (g i) (r i)) : value (∑ i ∈ s,g i) (∑ i ∈ s,r i) := by
  unfold value
  simp_rw [map_sum]
  exact hasSum_sum h

def head (F : Ser) (j : ℕ) := ∑ i ∈ range (j+1), coeff i F
theorem value.block (h : value F x) (D : ℝ) (j : ℕ) :
    value (Lane.block F D j) (D^j*(x-head F j)) := by
  unfold value
  rw [← hasSum_nat_add_iff' 1,sum_range_one,coeff_zero_eq_constantCoeff_apply,
    block_low,sub_zero]
  have h' := (hasSum_nat_add_iff' (j+1)).mpr (show HasSum _ _ from h)
  apply (h'.mul_left (D^j)).congr_fun
  intro n
  rw [block_coeff,show j+(n+1)=n+(j+1) by omega]

#print axioms value.mul
#print axioms value.pow
#print axioms value.block
end
end E68.Lane
