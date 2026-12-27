import Mathlib.Tactic.LinearCombination
import CrownZeros
namespace E68.Crown
open Finset
noncomputable section
set_option maxHeartbeats 1300000

theorem AI2 {F : Type} [Field F] {A B x y u v a b : F}
    (h0 : A*y+B*x^2=0) (h1 : A*(y+a)+B*(x+u)^2=0)
    (h2 : A*(y+a+b)+B*(x+u+v)^2=0) :
    (A*a-B*u^2)*v - (A*b+B*v^2)*u = 0 := by
  linear_combination v*(h1-h0) - u*(h2-h1)

variable (p : ℕ) [Fact p.Prime]
def positions (A B : ZMod p) (n k : ℕ) :=
  (range n).filter (fun i => A*Z p i (2*k)+B*Z p i k^2 = 0)
def groupSum (i g k : ℕ) := ∑ a ∈ range g, base p i a ^ k
theorem next_sum (i g k : ℕ) : Z p (i+g) k = Z p i k + groupSum p i g k := by
  rw [Z,show i+g+1=i+1+g by omega,sum_range_add]
  rfl

theorem twice {n k i g h : ℕ} {A B : ZMod p}
    (ht : i ∈ twins (twins (positions p A B n k) g) h) :
    let r := i+(g+1)
    let u := groupSum p i (g+1) k
    let v := groupSum p r (h+1) k
    (A * groupSum p i (g+1) (2*k) - B*u^2)*v -
      (A * groupSum p r (h+1) (2*k) + B*v^2)*u = 0 := by
  obtain ⟨hu,hv⟩ := mem_filter.mp ht
  obtain ⟨h0,h1⟩ := mem_filter.mp hu
  have h2 := (mem_filter.mp hv).2
  have hx := (mem_filter.mp h0).2
  have hy := (mem_filter.mp h1).2
  have hz := (mem_filter.mp h2).2
  rw [show i+g+1=i+(g+1) by omega,next_sum,next_sum p i _ k] at hy
  rw [show i+h+1+g+1=i+(g+1)+(h+1) by omega,
    next_sum p (i+(g+1)) _ (2*k),next_sum p (i+(g+1)) _ k,
    next_sum p i _ (2*k),next_sum p i _ k] at hz
  exact AI2 hx hy hz

#print axioms AI2
#print axioms twice
end
end E68.Crown
