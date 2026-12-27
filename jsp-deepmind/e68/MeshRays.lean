import MeshPair
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Factorial.Basic
namespace E68.Mesh
open Finset
noncomputable section
variable {ι A : Type} [CommRing A]
def raysPoly (s : Finset ι) (x : ι → A) (a : A) :=
  ∑ I ∈ s.powerset, (a-I.card)*∏ i ∈ I, -x i

/-- a=0 即对带符号的基本对称函数按次数加权。 -/
theorem geo (s : Finset ι) (x z : ι → A) (a : A)
    (h : ∀ i ∈ s, z i * (1 - x i) = x i) :
    raysPoly s x a = (a + ∑ i ∈ s, z i) * ∏ i ∈ s, (1-x i) := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => simp [raysPoly]
  | @insert i s hi ih =>
    have e : raysPoly (insert i s) x a = raysPoly s x a - x i * raysPoly s x (a-1) := by
      rw [raysPoly,raysPoly,raysPoly,sum_powerset_insert hi,sub_eq_add_neg,
        ← neg_mul,mul_sum]
      congr 1
      apply sum_congr rfl
      intro I hh
      have hf := notMem_mono (mem_powerset.mp hh) hi
      rw [card_insert_of_notMem hf,prod_insert hf]
      push_cast
      ring
    have hs : ∀ j ∈ s, z j * (1-x j) = x j :=
      fun j hj => h j (mem_insert_of_mem hj)
    rw [e, ih _ hs, ih _ hs,sum_insert hi,prod_insert hi]
    have hx := h i (mem_insert_self i s)
    linear_combination -(∏ j ∈ s, (1 - x j)) * hx

theorem factorial_geo (s : Finset ℕ) :
    raysPoly s (fun i => (1:ℚ)/(i+2).factorial) 0 =
    (∑ i ∈ s, 1/((i+2).factorial-1:ℚ)) *
       ∏ i ∈ s, (1-1/((i+2).factorial:ℚ)) := by
  rw [geo s _ (fun i => 1/((i+2).factorial-1:ℚ)),zero_add]
  intro i _
  have h1 : (1:ℚ) < (i+2).factorial := by
    exact_mod_cast lt_of_lt_of_le (by omega : 1 < i+2) (Nat.self_le_factorial _)
  have ha : ((i+2).factorial:ℚ) ≠ 0 := by linarith
  have hb : ((i+2).factorial:ℚ)-1 ≠ 0 := by linarith
  field_simp

#print axioms geo
#print axioms factorial_geo
end
end E68.Mesh
