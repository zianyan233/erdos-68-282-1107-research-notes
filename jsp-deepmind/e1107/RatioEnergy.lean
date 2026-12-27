import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! BH：第三比 Cauchy 和异表比值加性能量。可先在足够大的循环群中计算。 -/
namespace Erdos1107.RatioEnergy
open Finset
noncomputable section
variable {G : Type*} [AddCommGroup G] [Fintype G]
def add (a b : G → ℝ) (t : G) := ∑ x, a x * b (t-x)
def gap (a : G → ℝ) (d : G) := ∑ x, a x * a (x+d)
def energy (a : G → ℝ) := ∑ d, (gap a d)^2
def triples (a b c : G → ℝ) (h : G) := ∑ t, add a b t * c (h-t)

lemma reflect (a : G → ℝ) (h : G) : ∑ t, a (h-t)^2 = ∑ t, a t^2 :=
  (Equiv.subLeft h).sum_comp (fun t => a t^2)

theorem mixed (a b : G → ℝ) : ∑ t, (add a b t)^2 = ∑ d, gap a d * gap b d := by
  have aux (x y : G) :
      ∑ t, a x * b (t-x) * (a y * b (t-y)) = a x * a y * gap b (y-x) := by
    unfold gap
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun t => ?_
    change _ = _ * (b (t-y) * b (t-y+(y-x)))
    rw [show t-y+(y-x)=t-x by abel]
    ring
  unfold add
  simp_rw [sq,sum_mul_sum]
  rw [sum_comm]
  conv_rhs =>
    arg 2
    ext d
    lhs
    unfold gap
  simp_rw [sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun y => ?_
  change _ = a x * a (x+(y-x)) * gap b (y-x)
  rw [aux,show x+(y-x)=y by abel]

theorem mixed_sq (a b : G → ℝ) :
    (∑ t, (add a b t)^2)^2 ≤ energy a * energy b := by
  rw [mixed]
  exact sum_mul_sq_le_sq_mul_sq univ (gap a) (gap b)

theorem third (a b c : G → ℝ) (h : G) :
    triples a b c h ^ 4 ≤ energy a * energy b * (∑ t, c t^2)^2 := by
  have hu := sum_mul_sq_le_sq_mul_sq univ (add a b) (fun t => c (h-t))
  rw [reflect c h] at hu
  change triples a b c h ^ 2 ≤ _ at hu
  rw [show 4=2*2 by rfl,pow_mul]
  refine le_trans (pow_le_pow_left₀ (sq_nonneg _) hu 2) ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (mixed_sq a b) (sq_nonneg _)

theorem height (a b c : G → ℝ) (h : G) {M D : ℝ} (hd : 0 ≤ D)
    (ha : energy a ≤ M^4*D) (hb : energy b ≤ M^4*D)
    (hc : ∑ t, c t^2 ≤ M^2) :
    triples a b c h ^ 4 ≤ M^12*D^2 := by
  apply le_trans (third a b c h)
  have hn : 0 ≤ energy b := sum_nonneg fun _ _ => sq_nonneg _
  have hm := mul_le_mul ha hb hn (mul_nonneg (by positivity) hd)
  refine le_trans (mul_le_mul hm (pow_le_pow_left₀
    (sum_nonneg fun _ _ => sq_nonneg _) hc 2) (sq_nonneg _) (mul_self_nonneg _)) ?_
  apply le_of_eq
  ring

#print axioms mixed
#print axioms mixed_sq
#print axioms third
#print axioms height
end
end Erdos1107.RatioEnergy
