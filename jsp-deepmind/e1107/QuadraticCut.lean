import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
/-! AP：加权形式的三次极化、一个首向量时的第三与第四次数冲突，以及余维压缩。 -/
namespace Erdos1107.QuadraticCut
open Finset
variable {I : Type*} [Fintype I]

def T (p x y z : I → ℝ) := ∑ i, p i*x i*y i*z i
def F (p x : I → ℝ) := T p x x x

theorem expand (p x y : I → ℝ) (a b : ℝ) :
    F p (fun i => a*x i+b*y i) =
    a^3*F p x+3*a^2*b*T p x x y+3*a*b^2*T p x y y+b^3*F p y := by
  unfold F T
  simp only [Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem whole_line {p x y : I → ℝ} (hx : F p x=0) (hy : F p y=0)
    (h₁ : T p x x y=0) (h₂ : T p x y y=0) (a b : ℝ) :
    F p (fun i => a*x i+b*y i)=0 := by
  rw [expand, hx, hy, h₁, h₂]
  ring

theorem positive {p u w : I → ℝ} (hp : ∀ i, 0<p i) (hw : ∀ i, 0<w i)
    (hu : ∃ i, u i≠0) : 0<T p u u w := by
  obtain ⟨i,hi⟩ := hu
  unfold T
  apply sum_pos' _ ⟨i,mem_univ i,?_⟩
  · intro j _
    rw [mul_assoc (p j), ←sq]
    have := hp j
    have := hw j
    positivity
  · rw [mul_assoc (p i), ←sq]
    have := hp i
    have := hw i
    positivity

theorem shift_obstruction {p u w v : I → ℝ} {q s : ℝ}
    (hA : 0<T p u u w) (hq : q≠0)
    (h₆ : F p u=0) (h₅ : T p u u v=0)
    (h₄ : T p u u w*q+T p u v v=0)
    (k₄ : T p u u w*s+T p u (fun i => v i+u i) (fun i => v i+u i)=0)
    (h₃ : F p v+6*q*T p u w v=0)
    (k₃ : F p (fun i => v i+u i)+6*s*T p u w (fun i => v i+u i)=0) : False := by
  have u1 : T p u (fun i => v i+u i) (fun i => v i+u i)=
      T p u v v+2*T p u u v+F p u := by
    unfold F T
    simp only [Finset.mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have u2 : T p u w (fun i => v i+u i)=T p u w v+T p u u w := by
    unfold T
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have u3 : F p (fun i => v i+u i)=F p v+3*T p u v v+3*T p u u v+F p u := by
    unfold F T
    simp only [Finset.mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [u1,h₅,h₆] at k₄
  have es : s=q := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show T p u u w*(s-q)=0 from ?_)).resolve_left hA.ne'
    linear_combination k₄-h₄
  rw [es,u3,u2,h₅,h₆] at k₃
  apply mul_ne_zero hq hA.ne'
  linear_combination k₃/3-h₃/3-h₄

#print axioms expand
#print axioms whole_line
#print axioms positive
#print axioms shift_obstruction
end Erdos1107.QuadraticCut
