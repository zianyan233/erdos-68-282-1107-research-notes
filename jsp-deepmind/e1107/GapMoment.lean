import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! BG §3：Hölder 端点权与近对二矩上界指数的凸插值。 -/
namespace Erdos1107.GapMoment
noncomputable section
open Finset

def cost (t y : ℝ) : ℝ := t + max (t-y) 0

theorem interp {t y : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y) (hu : y ≤ 1/2) :
    cost t y ≤ (1-2*y)*cost t 0 + 2*y*cost t (1/2) := by
  unfold cost
  rw [sub_zero,max_eq_left ht]
  have h₁ : 0 ≤ (1-2*y)*t := mul_nonneg (by linarith) ht
  have h₂ := mul_le_mul_of_nonneg_left (le_max_left (t-1/2) 0) hy
  have h₃ := mul_le_mul_of_nonneg_left (le_max_right (t-1/2) 0) hy
  rcases le_total (t-y) 0 with h|h
  · rw [max_eq_right h]
    nlinarith only [h₁,h₃]
  · rw [max_eq_left h]
    nlinarith only [h₂]

variable {ι : Type*} (S : Finset ι) (w t : ι → ℝ)
def total (y : ℝ) : ℝ := ∑ i ∈ S, w i * cost (t i) y

theorem full_bound {d y : ℝ} (hw : ∀ i ∈ S, 0 ≤ w i) (ht : ∀ i ∈ S, 0 ≤ t i)
    (h₀ : total S w t 0 ≤ 2*d) (h₁ : total S w t (1/2) ≤ d) (hy : 0 ≤ y) :
    total S w t y ≤ max d (2*(1-y)*d) := by
  rcases le_total y (1/2) with h|h
  · apply le_trans _ (le_max_right _ _)
    calc
      _ ≤ ∑ i ∈ S, w i * ((1-2*y)*cost (t i) 0 + 2*y*cost (t i) (1/2)) :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (interp (ht i hi) hy h) (hw i hi)
      _ = (1-2*y)*total S w t 0 + 2*y*total S w t (1/2) := by
        unfold total
        rw [mul_sum,mul_sum,← sum_add_distrib]
        apply sum_congr rfl
        intros
        ring
      _ ≤ _ := by
        nlinarith only [mul_le_mul_of_nonneg_left h₀ (show 0≤1-2*y by linarith),
          mul_le_mul_of_nonneg_left h₁ hy]
  · apply le_trans _ (le_max_left _ _)
    refine le_trans (sum_le_sum ?_) h₁
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hw i hi)
    exact add_le_add le_rfl (max_le_max (sub_le_sub_left h _) le_rfl)

theorem small {x k : ℝ} (hx : 0<x) (hk : 2≤k)
    (hl : k*x≤1/2) (hu : 1/2<(k+1)*x) :
    1/k ≤ 3*x ∧ (1/2-x)*(1/k) ≤ x ∧ cost (k*x) (1/2) = k*x := by
  have hk' : 0<k := by linarith
  refine ⟨(div_le_iff₀ hk').mpr ?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right hk hx.le]
  · rw [← mul_div_assoc,mul_one]
    exact (div_le_iff₀ hk').mpr (by linarith)
  · unfold cost
    rw [max_eq_right (sub_nonpos.mpr hl),add_zero]

theorem tiny_weight {x u v : ℝ} (hx : x ≤ u) (hv : 0≤v)
    (h : (1/2-x)*v ≤ x) : (1/2-u)*v ≤ x :=
  le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hx _) hv) h

theorem two_weights {u v : ℝ} (hu : u≤1/16) (hv : 0≤v) (h : (1/2-u)*v ≤ u) :
    0 ≤ 1-2*v ∧ v≤1/7 := by
  have := mul_le_mul_of_nonneg_right hu hv
  constructor <;> nlinarith

theorem heavy {a u v : ℝ} (ha : 1/4<a) (hu : 0≤u)
    (hb : 3*a+4*u≤1) (hv : 0≤v) (hw : (1/2-u)*v≤u) :
    ((1-2*v)*cost a (1/2)+v*cost (2*a) (1/2)+u)*(1/2-u)
      ≤ (1/3)*(1/2-u)-(7/3)*u^2 := by
  have hu' : 0≤1/2-u := by linarith
  have h₁ := mul_le_mul_of_nonneg_right hb hu'
  have h₂ := mul_le_mul_of_nonneg_right hw (show 0 ≤ 2*a-1/2 by linarith)
  have h₃ := mul_le_mul_of_nonneg_right hb hu
  have _ := hv
  unfold cost
  rw [max_eq_right (show a-1/2≤0 by linarith),max_eq_left (show 0≤2*a-1/2 by linarith)]
  nlinarith only [h₁,h₂,h₃]

theorem strict_heavy {a u v : ℝ} (ha : 1/4<a) (hu : 0<u)
    (hb : 3*a+4*u≤1) (hv : 0≤v) (hw : (1/2-u)*v≤u) :
    (1-2*v)*cost a (1/2)+v*cost (2*a) (1/2)+u < 1/3 := by
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 1/2-u by linarith)
  exact lt_of_le_of_lt (heavy ha hu.le hb hv hw) (sub_lt_self _ (by positivity))

#print axioms interp
#print axioms full_bound
#print axioms small
#print axioms tiny_weight
#print axioms two_weights
#print axioms heavy
#print axioms strict_heavy
end
end Erdos1107.GapMoment
