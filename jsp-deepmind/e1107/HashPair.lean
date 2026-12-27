import GramFrame
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.FieldSimp

/-! AL 的素数取样：随机仿射超平面的精确均值和协方差。 -/
noncomputable section
namespace Erdos1107.Frame
open Finset
variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I]

def affine (s : (I → F) × F) (x : I → F) : F :=
   (∑ i, s.1 i * x i) + s.2

def ctr (t : F) : ℝ := (if t=0 then (Fintype.card F : ℝ) else 0) - 1

lemma ctr_sum : ∑ t : F, ctr t = 0 := by
  simp [ctr,sum_sub_distrib]

lemma ctr_square : ∑ t : F, ctr t ^ 2 =
    (Fintype.card F : ℝ) * (Fintype.card F - (1:ℝ)) := by
  have h (t : F) : ctr t ^ 2 =
      (if t=0 then (Fintype.card F : ℝ)^2-2*(Fintype.card F:ℝ) else 0) + 1 := by
    by_cases h : t=0 <;> simp [ctr,h]; ring
  simp_rw [h,sum_add_distrib]
  simp
  ring

omit [DecidableEq F] in
lemma sum_shift (x : F) (f : F → ℝ) : ∑ u, f (x+u) = ∑ u, f u := by
  exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (by intro; rfl)

lemma square_hash [DecidableEq I] (x : I → F) : ∑ s : (I → F) × F, ctr (affine s x)^2 =
    (Fintype.card ((I → F) × F) : ℝ) * (Fintype.card F - (1:ℝ)) := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ _a : I → F, ∑ t : F, ctr t ^ 2 := by
      refine sum_congr rfl (fun a _ => ?_)
      exact sum_shift (∑ i, a i * x i) (fun t => ctr t ^ 2)
    _ = _ := by rw [ctr_square, sum_const, card_univ, nsmul_eq_mul,
                    Fintype.card_prod, Nat.cast_mul,mul_assoc]

omit [Fintype F] [DecidableEq F] in
/-- 固定 x，分别平移斜率、截距令 y 的值任意变，且 x 的值不变。 -/
lemma move {x y : I → F} (h : x≠y) (t : F) :
    ∃ e : ((I → F) × F) ≃ ((I → F) × F),
     ∀ s, affine (e s) x = affine s x ∧ affine (e s) y = affine s y + t := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  let c := t / (y i - x i)
  let b : (I → F) × F := ((fun j => if i=j then c else 0), -(c*x i))
  refine ⟨Equiv.addRight b, fun s => ?_⟩
  have hv (v : I → F) : affine (s+b) v = affine s v + c * (v i-x i) := by
    simp [affine, b, add_mul, sum_add_distrib, ite_mul]
    ring
  change affine (s+b) x = _ ∧ affine (s+b) y = _
  rw [hv,hv]
  simp [c, sub_ne_zero.mpr (Ne.symm hi)]

lemma pair_hash [DecidableEq I] {x y : I → F} (h : x≠y) :
    ∑ s : (I → F) × F, ctr (affine s x) * ctr (affine s y) = 0 := by
  let S := ∑ s : (I → F) × F, ctr (affine s x) * ctr (affine s y)
  have hz (t : F) : S = ∑ s : (I → F) × F, ctr (affine s x)*ctr (affine s y+t) := by
    obtain ⟨e,he⟩ := move h t
    symm
    refine Fintype.sum_equiv e _ _ (fun s => ?_)
    rw [(he s).1,(he s).2]
  have ha : (Fintype.card F:ℝ)*S = 0 := by
    rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
    rw [sum_congr rfl (fun t _ => hz t), sum_comm]
    apply sum_eq_zero
    intro s _
    rw [← mul_sum, sum_shift (affine s y) ctr, ctr_sum, mul_zero]
  exact (mul_eq_zero.mp ha).resolve_left (by positivity)

#print axioms square_hash
#print axioms move
#print axioms pair_hash
end Erdos1107.Frame
