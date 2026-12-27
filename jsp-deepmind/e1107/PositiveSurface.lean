import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! AR/AS：任意 r 的正点不能在正系数幂和等位面的实直线上。 -/
namespace Erdos1107.Surface
open Finset
variable {I : Type*} [Fintype I]

noncomputable def value (r : ℕ) (c x : I → ℝ) := ∑ i, c i * x i ^ r

theorem strict_mid {r : ℕ} (hr : 2≤r) {c x y : I → ℝ}
    (hc : ∀ i, 0<c i) (hx : ∀ i, 0≤x i) (hy : ∀ i, 0≤y i) (hd : x≠y) :
    value r c (fun i => (x i+y i)/2) < (value r c x+value r c y)/2 := by
  have hh : (0:ℝ)<1/2 := by norm_num
  have h2 : (1:ℝ)/2+1/2=1 := by norm_num
  have hi (i : I) (e : x i ≠ y i) :
      c i*((x i+y i)/2)^r < (c i*x i^r+c i*y i^r)/2 := by
    have h := (strictConvexOn_pow hr).2 (show x i ∈ Set.Ici (0:ℝ) from hx i)
        (show y i ∈ Set.Ici (0:ℝ) from hy i) e hh hh h2
    simp only [smul_eq_mul] at h
    rw [show (x i+y i)/2=1/2*x i+1/2*y i by ring]
    exact lt_of_lt_of_eq (mul_lt_mul_of_pos_left h (hc i)) (by ring)
  obtain ⟨j,he⟩ := Function.ne_iff.mp hd
  unfold value
  rw [← sum_add_distrib, div_eq_mul_inv, sum_mul]
  simp_rw [← div_eq_mul_inv]
  apply sum_lt_sum _ ⟨j,mem_univ j,hi j he⟩
  intro i _
  by_cases h : x i=y i
  · simp only [h,show ∀ a : ℝ, (a+a)/2=a from fun a => by ring]
    exact le_rfl
  · exact (hi i h).le

theorem no_segment {r : ℕ} (hr : 2≤r) {c x y : I → ℝ}
    (hc : ∀ i, 0<c i) (hx : ∀ i, 0≤x i) (hy : ∀ i, 0≤y i)
    (ea : value r c x=value r c y)
    (eb : value r c (fun i => (x i+y i)/2)=value r c x) : x=y := by
  by_contra hd
  have h := strict_mid hr hc hx hy hd
  rw [eb,ea] at h
  linarith

#print axioms strict_mid
#print axioms no_segment
end Erdos1107.Surface
