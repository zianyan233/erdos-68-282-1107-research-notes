import CrossCubic
import Mathlib.Topology.Algebra.Ring.Basic

/-! BO：切片邻域上，两对差为零必使四根同时为零；
只用两阶导数的等式及连续性，不需要幂级数递推。 -/
namespace Erdos1107.Cross
open Filter Topology
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem vanish_second {u v a b : K} (h0 : u^3+v^3=0)
    (h1 : u^2*a+v^2*b=0) (hu : u ≠ 0) : u*a^2+v*b^2=0 := by
  apply (mul_eq_zero.mp (show u^3 * (u*a^2+v*b^2) = 0 from ?_)).resolve_left
    (pow_ne_zero _ hu)
  linear_combination (u^2*a - v^2*b) * h1 + v*b^2*h0

omit [CharZero K] in
theorem cut_rigid {u v a b c d : K} (h0 : u^3+v^3=0)
    (h1 : u^2*a+v^2*b=0)
    (h2 : 2*u+2*u*a^2+2*v*b^2+u^2*c+v^2*d=0)
    (hn : (2+u*c)^3+(u*d)^3 ≠ 0) : u=0 ∧ v=0 := by
  by_cases hu : u=0
  · subst u
    simp at h0
    exact ⟨rfl,h0⟩
  have h : u*(2+u*c) = -(v^2*d) := by
    linear_combination h2 - 2*vanish_second h0 h1 hu
  have hv : v^3 = -u^3 := by linear_combination h0
  exfalso
  apply mul_ne_zero (pow_ne_zero 3 hu) hn
  rw [mul_add, ← mul_pow,h,neg_pow, mul_pow (v^2),← pow_mul,show 2*3=3*2 from rfl,
    pow_mul,hv]
  ring

variable [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]
  {E : Type*} [TopologicalSpace E] {o : E}

theorem slice_near {u v a b c d : E → K}
    (hu : u o=0) (fu : ContinuousAt u o) (fc : ContinuousAt c o)
    (fd : ContinuousAt d o)
    (h0 : ∀ᶠ x in 𝓝 o, u x^3+v x^3=0)
    (h1 : ∀ᶠ x in 𝓝 o, u x^2*a x+v x^2*b x=0)
    (h2 : ∀ᶠ x in 𝓝 o, 2*u x+2*u x*a x^2+2*v x*b x^2+u x^2*c x+v x^2*d x=0) :
    ∀ᶠ x in 𝓝 o, u x=0 ∧ v x=0 := by
  have h : ContinuousAt (fun x => (2+u x*c x)^3+(u x*d x)^3) o :=
    ((continuousAt_const.add (fu.mul fc)).pow 3).add ((fu.mul fd).pow 3)
  have hn := h.eventually_ne (y:=0) (by rw [hu];norm_num)
  filter_upwards [h0,h1,h2,hn] with x p q r t
  exact cut_rigid p q r t

#print axioms vanish_second
#print axioms cut_rigid
#print axioms slice_near
end Erdos1107.Cross
