import QuadraticCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! BO：符号表、二次部及正性障碍。 -/
namespace Erdos1107.Cross
open QuadraticCut
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem hadamard (x y z : K) :
    (x+y+z)^3+(x-y-z)^3+(-x+y-z)^3+(-x-y+z)^3 = 24*x*y*z := by ring

theorem cubic_weight {a b c d m : K}
    (h : ∀ x y z : K, a*(x+y+z)^3+b*(x-y-z)^3+c*(-x+y-z)^3+d*(-x-y+z)^3 =
      m*x*y*z) : a=b ∧ a=c ∧ a=d ∧ m=24*a := by
  have hx := h 1 0 0
  have hy := h 0 1 0
  have hz := h 0 0 1
  have he := h 1 1 1
  have ha : a=b := by linear_combination hy/2+hz/2
  have hb : a=c := by linear_combination hx/2+hz/2
  have hc : a=d := by linear_combination hx/2+hy/2
  refine ⟨ha,hb,hc,?_⟩
  rw [← ha,← hb,← hc] at he
  linear_combination -he

theorem square_rank {a b c d : K}
    (h : ∀ x y z : K, a*(x+y+z)^2+b*(x-y-z)^2+c*(-x+y-z)^2+d*(-x-y+z)^2=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  have ha := h 1 1 1
  have hb := h 1 (-1) (-1)
  have hc := h (-1) 1 (-1)
  have hd := h (-1) (-1) 1
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination (11*ha-hb-hc-hd)/96
  · linear_combination (11*hb-ha-hc-hd)/96
  · linear_combination (11*hc-ha-hb-hd)/96
  · linear_combination (11*hd-ha-hb-hc)/96

omit [CharZero K] in
theorem slice_identity {x y z t : K} (h : x^3+y^3+z^3+t^3=0) :
    3*(x-y)^2*(x+y) + 3*(z-t)^2*(z+t) + (x+y)^3+(z+t)^3=0 := by
  linear_combination 4*h

theorem opposite_pairs {a b c d : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ x y : K, (a*x)^3+(b*y)^3+(c*x+d*y)^3=0) : False := by
  have hc : c ≠ 0 := by
    intro he
    have hz := h 1 0
    simp [he,ha] at hz
  have hd : d ≠ 0 := by
    intro he
    have hz := h 0 1
    simp [he,hb] at hz
  have hz : c*d^2=0 := by
    linear_combination (h 1 1 + h 1 (-1) - 2*h 1 0)/6
  exact mul_ne_zero hc (pow_ne_zero 2 hd) hz

section Real
variable {I : Type*} [Fintype I] {p x y : I → ℝ}

theorem convex_cubes (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, 0 ≤ x i) :
    2*F p x ≤ F p (fun i => 1*x i+1*y i) + F p (fun i => 1*x i+(-1)*y i) := by
  have h : 0 ≤ T p x y y := by
    apply Finset.sum_nonneg
    intro i _
    rw [mul_assoc (p i*x i), ← sq]
    have hp' := hp i
    have hx' := hx i
    positivity
  rw [expand,expand]
  linarith

theorem no_product_line (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, 0 ≤ x i)
    {m a b : ℝ} (hm : 0 < m) (ha : 0 < a)
    (h : ∀ t : ℝ, F p (fun i => 1*x i+t*y i) = m*(1-a*t^2+b*t^3)) : False := by
  have he := h 0
  norm_num at he
  have hh := convex_cubes (y:=y) hp hx
  rw [h 1,h (-1),he] at hh
  linarith [mul_pos hm ha]

theorem real_split (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, 0 ≤ x i)
    {m : ℝ} (hm : 0 < m)
    (h : ∀ t : ℝ, F p (fun i => 1*x i+t*y i) = m*(1+t)*(1-t)) : False := by
  apply no_product_line (y:=y) hp hx (a:=1) (b:=0) hm (by norm_num)
  intro t
  rw [h]
  ring

theorem complex_pair (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, 0 ≤ x i)
    {m : ℝ} (hm : 0 < m)
    (h : ∀ t : ℝ, F p (fun i => 1*x i+t*y i) = m*(1+t)^2*(1-2*t)) : False := by
  apply no_product_line (y:=y) hp hx (a:=3) (b:=-2) hm (by norm_num)
  intro t
  rw [h]
  ring
end Real

#print axioms hadamard
#print axioms cubic_weight
#print axioms square_rank
#print axioms slice_identity
#print axioms opposite_pairs
#print axioms convex_cubes
#print axioms no_product_line
#print axioms real_split
#print axioms complex_pair
end Erdos1107.Cross
