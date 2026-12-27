import GramFrame
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! BA：带权 Jensen、短边集的节省及同一纤维上的双重权重核。 -/
noncomputable section
namespace Erdos1107.Fibre
open Finset
variable {I : Type*} {s : Finset I}

lemma sum_div (t : Finset I) (f : I → ℝ) (y : ℝ) :
    (∑ i∈t, f i)/y=∑ i∈t, f i/y := by simp only [div_eq_mul_inv, sum_mul]

theorem weighted (k : ℕ) (x w : I → ℝ) (hx : ∀ i ∈ s, 0≤x i) (hw : ∀ i ∈ s, 0<w i) :
    (∑ i ∈ s, x i)^(k+1) ≤ (∑ i ∈ s, w i)^k * ∑ i ∈ s, (x i)^(k+1)/(w i)^k := by
  rcases s.eq_empty_or_nonempty with h|h
  · subst s; simp
  let S := ∑ i ∈ s, w i
  have hs : 0<S := Finset.sum_pos hw h
  have h0 (i) (hi : i∈s) : 0≤w i/S := (div_pos (hw i hi) hs).le
  have h1 : ∑ i ∈ s, w i/S=1 := by rw [←sum_div]; exact div_self hs.ne'
  have hmem (i) (hi : i∈s) : x i/w i∈Set.Ici (0:ℝ) := div_nonneg (hx i hi) (hw i hi).le
  have hj := (convexOn_pow (k+1)).map_sum_le h0 h1 hmem
  simp only [smul_eq_mul] at hj
  have e : ∑ i ∈ s, w i/S*(x i/w i)=(∑ i ∈ s, x i)/S := by
    rw [sum_div]
    refine sum_congr rfl fun i hi => ?_
    have := hw i hi
    field_simp
  rw [e,div_pow] at hj
  apply le_trans ((div_le_iff₀ (by positivity : 0<S^(k+1))).mp hj)
  change _ ≤ S^k * _
  rw [sum_mul,mul_sum]
  refine le_of_eq (sum_congr rfl fun i hi => ?_)
  have := hw i hi
  rw [div_pow,pow_succ (w i),pow_succ S]
  field_simp

theorem rare (w : I → ℝ) :
    (∑ i ∈ s, w i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, w i^2 := by
  simpa using s.sum_mul_sq_le_sq_mul_sq (fun _ => (1:ℝ)) w

/-- 若每个被选点的幅度平方 x 至多为单位根截断的四倍，
    令 T 是全纤维截断幅度平方之和，m=T/x。换元只需支付常数 4。 -/
theorem inverse_mass (x : I → ℝ) {T : ℝ} (ht : 0<T)
    (hh : ∑ i∈s, x i ≤ 4*T) : ∑ i∈s, (T/x i)⁻¹ ≤ 4 := by
  simp only [inv_div,← sum_div]
  exact (div_le_iff₀ ht).mpr hh

theorem forward_mass (k : ℕ) (x : I → ℝ) {T : ℝ} (ht : 0≤T)
    (hx : ∀ i∈s, 0<x i) (hh : ∑ i∈s, x i ≤ 4*T) :
    ∑ i∈s, x i^(k+1)*(T/x i)^k ≤ 4*T^(k+1) := by
  calc
    _ = (∑ i∈s, x i) * T^k := by
      rw [sum_mul]
      refine sum_congr rfl fun i hi => ?_
      have := hx i hi
      rw [div_pow,pow_succ]
      field_simp
    _ ≤ 4*T*T^k := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by ring

#print axioms weighted
#print axioms rare
#print axioms inverse_mass
#print axioms forward_mass
end Erdos1107.Fibre
