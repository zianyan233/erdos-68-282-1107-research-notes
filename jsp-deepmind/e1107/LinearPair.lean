import Mathlib.NumberTheory.FLT.MasonStothers
import Mathlib.Tactic.Ring

/-! AW、AX 的纤维边界：即使允许零、常数和任意特征，也不可能只用两项。 -/
namespace Erdos1107.Poly
open Polynomial UniqueFactorizationMonoid EuclideanDomain
variable {K : Type*} [Field K] [DecidableEq K]

def three (f : K[X]) : Prop := (radical f)^3 ∣ f

lemma bound_rad {f : K[X]} (h : three f) (hf : f ≠ 0) :
    2*f.natDegree ≤ 3*(divRadical f).natDegree := by
  have e := natDegree_le_of_dvd h hf
  rw [natDegree_pow] at e
  have he := Polynomial.natDegree_mul (radical_ne_zero (a:=f)) (divRadical_ne_zero hf)
  rw [radical_mul_divRadical] at he
  omega

lemma cube_X {f : K[X]} (h : three f) (hx : X ∣ f) : X^3 ∣ f := by
  by_cases hf : f=0
  · rw [hf]; exact dvd_zero _
  have he := radical_dvd_radical hx hf
  have ep := radical_pow_of_prime (prime_X (R:=K)) (n:=1) (by decide)
  rw [pow_one] at ep
  rw [ep,normalize_dvd_iff] at he
  exact (pow_dvd_pow_of_dvd he 3).trans h

omit [DecidableEq K] in
lemma low_diff (f : K[X]) :
    (derivative f * X - f).natDegree ≤ f.natDegree := by
  by_cases hf : f.natDegree=0
  · have he : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero hf
    conv_lhs => rw [he,derivative_C,zero_mul,zero_sub,natDegree_neg,natDegree_C]
    exact Nat.zero_le _
  apply (natDegree_sub_le _ _).trans
  apply max_le _ le_rfl
  refine natDegree_mul_le.trans ?_
  rw [natDegree_X]
  have := natDegree_derivative_le f
  omega

theorem not_pair {f g : K[X]} (hf : three f) (hg : three g) (hs : f+g=X) : False := by
  let E := derivative f*g - f*derivative g
  have ef : E = derivative f*X-f := by
    have h : derivative f+derivative g=1 := by rw [← map_add,hs,derivative_X]
    dsimp [E]
    rw [←hs, show derivative g=1-derivative f by rw [←h];ring]
    ring
  have eg : -E = derivative g*X-g := by
    have h : derivative f+derivative g=1 := by rw [← map_add,hs,derivative_X]
    dsimp [E]
    rw [←hs, show derivative f=1-derivative g by rw [←h];ring]
    ring
  have e0 : E=0 := by
    by_contra he
    have hf' : f≠0 := fun h => he (by simp [E,h])
    have hg' : g≠0 := fun h => he (by simp [E,h])
    have hd : divRadical f * divRadical g ∣ E :=
       dvd_sub (mul_dvd_mul (divRadical_dvd_derivative f) (divRadical_dvd_self g))
               (mul_dvd_mul (divRadical_dvd_self f) (divRadical_dvd_derivative g))
    have e := natDegree_le_of_dvd hd he
    rw [natDegree_mul (divRadical_ne_zero hf') (divRadical_ne_zero hg')] at e
    have h1 : E.natDegree ≤ f.natDegree := by rw [ef]; exact low_diff _
    have h2 : E.natDegree ≤ g.natDegree := by rw [← natDegree_neg E,eg]; exact low_diff _
    have h3 := bound_rad hf hf'
    have h4 := bound_rad hg hg'
    have h5 := natDegree_add_le f g
    rw [hs,natDegree_X] at h5
    omega
  rw [e0] at ef
  rw [e0,neg_zero] at eg
  have hx : X ∣ f := by
    exact ⟨_, (sub_eq_zero.mp ef.symm).symm.trans (mul_comm _ _)⟩
  have hy : X ∣ g := by
    exact ⟨_, (sub_eq_zero.mp eg.symm).symm.trans (mul_comm _ _)⟩
  have hh := dvd_add (cube_X hf hx) (cube_X hg hy)
  rw [hs] at hh
  have he := natDegree_le_of_dvd hh X_ne_zero
  simp [natDegree_pow] at he

#print axioms bound_rad
#print axioms cube_X
#print axioms not_pair
end Erdos1107.Poly
