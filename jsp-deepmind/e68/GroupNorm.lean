import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.HahnSeries.Valuation
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
/-! 同值收集后，在 Hahn 域上用非阿基米德大小代替 t→∞。 -/
namespace E68.Grouped
open Finset Polynomial
noncomputable section

structure Size (K : Type*) [Field K] where
  w : K → ℝ
  nonneg (x : K) : 0 ≤ w x
  zero : w 0 = 0
  one : w 1 = 1
  neg (x : K) : w (-x) = w x
  mul (x y : K) : w (x*y) = w x * w y
  add (x y : K) : w (x+y) ≤ max (w x) (w y)

namespace Size
variable {K ι : Type*} [Field K] (s : Size K)

theorem pow (z : K) (n : ℕ) : s.w (z^n) = s.w z ^ n := by
  induction n with
  | zero => simp [s.one]
  | succ n ih => rw [pow_succ,s.mul,ih,pow_succ]

theorem prod (t : Finset ι) (f : ι → K) : s.w (∏ i ∈ t, f i) = ∏ i ∈ t, s.w (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [s.one]
  | @insert i t hi ih => rw [prod_insert hi,s.mul,ih,prod_insert hi]

theorem pre {x : K} (h : 0 < s.w x) : x ≠ 0 := by
  rintro rfl
  exact h.ne' s.zero

theorem quo {x y : K} (hy : 0 < s.w y) : s.w (x/y) = s.w x / s.w y :=
  (eq_div_iff hy.ne').mpr (by rw [← s.mul, div_mul_cancel₀ _ (s.pre hy)])

theorem sum_le {t : Finset ι} {u : ℝ} {f : ι → K} (hu : 0 ≤ u)
    (h : ∀ i ∈ t, s.w (f i) ≤ u) : s.w (∑ i ∈ t, f i) ≤ u := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa [s.zero]
  | @insert i t hi ih =>
    rw [sum_insert hi]
    exact (s.add _ _).trans (max_le (h i (mem_insert_self _ _))
      (ih fun j hj => h _ (mem_insert_of_mem hj)))

theorem sum_lt {t : Finset ι} {u : ℝ} {f : ι → K} (hu : 0 < u)
    (h : ∀ i ∈ t, s.w (f i) < u) : s.w (∑ i ∈ t, f i) < u := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa [s.zero]
  | @insert i t hi ih =>
    rw [sum_insert hi]
    exact lt_of_le_of_lt (s.add _ _) (max_lt (h i (mem_insert_self _ _))
      (ih fun j hj => h _ (mem_insert_of_mem hj)))

theorem sub (x y : K) : s.w (x-y) ≤ max (s.w x) (s.w y) := by
  simpa only [s.neg,sub_eq_add_neg] using s.add x (-y)

theorem lead {x y : K} (h : s.w y < s.w x) : s.w (x+y) = s.w x := by
  apply le_antisymm ((s.add x y).trans (max_le le_rfl h.le))
  have e := s.sub (x+y) y
  rw [add_sub_cancel_right] at e
  exact (le_max_iff.mp e).resolve_right (not_le.mpr h)

theorem dominant {x : K} {t : Finset ι} {f : ι → K} (hx : 0 < s.w x)
    (h : ∀ j ∈ t, s.w (f j) < s.w x) : s.w (x+∑ j ∈ t, f j) = s.w x :=
  s.lead (s.sum_lt hx h)
end Size
end
end E68.Grouped
