import FrameOriginal
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! 行列式饱和：从一个非零列子式得到所有饱和多项式行的共同清分母。 -/
namespace E68.Coupled
open Matrix Finset Polynomial
noncomputable section
set_option maxHeartbeats 1500000

abbrev Poly := Polynomial ℚ
abbrev Row (ι : Type) := ι → Poly
variable {ι : Type} {r : ℕ}

def cut (U : Fin r → Row ι) (J : Fin r → ι) : Matrix (Fin r) (Fin r) Poly :=
  Matrix.of (fun i j => U i (J j))

def aug (U : Fin r → Row ι) (J : Fin r → ι) (Q : Row ι) (a : ι) :=
  cut (Fin.cons Q U) (Fin.cons a J)

def good (U : Fin r → Row ι) (J : Fin r → ι) (Q : Row ι) :=
  ∀ a, (aug U J Q a).det = 0

theorem old (U : Fin r → Row ι) (J : Fin r → ι) (i : Fin r) :
    good U J (U i) := by
  intro a
  apply det_zero_of_row_eq (Fin.succ_ne_zero i)
  funext j
  simp [aug,cut]

theorem combi (U : Fin r → Row ι) (J : Fin r → ι) (Q : Row ι) (a : ι) :
    (aug U J Q a).det = ∑ j : Fin (r+1),
      (-1:Poly)^j.val * Q ((Fin.cons a J : Fin (r+1) → ι) j) *
      ((aug U J 0 a).submatrix Fin.succ j.succAbove).det := by
  rw [det_succ_row_zero]
  refine sum_congr rfl ?_
  intro j _
  have he : (aug U J Q a).submatrix Fin.succ j.succAbove =
      (aug U J 0 a).submatrix Fin.succ j.succAbove := by
    ext i k : 1
    simp [aug,cut]
  rw [he]
  simp [aug,cut]

theorem good.add {U : Fin r → Row ι} {J : Fin r → ι} {Q R : Row ι}
    (hq : good U J Q) (hr : good U J R) : good U J (Q+R) := by
  intro a
  have e := hq a
  have f := hr a
  rw [combi] at e f ⊢
  simp only [Pi.add_apply,mul_add,add_mul,sum_add_distrib,e,f,add_zero]

theorem good.scale_iff {U : Fin r → Row ι} {J : Fin r → ι} {Q : Row ι}
    {d : Poly} (hd : d ≠ 0) : good U J (d • Q) ↔ good U J Q := by
  have e (a : ι) : (aug U J (d • Q) a).det = d*(aug U J Q a).det := by
    rw [combi,combi,mul_sum]
    refine sum_congr rfl ?_
    intro j _
    rw [Pi.smul_apply,smul_eq_mul]
    ring
  simp only [good,e,mul_eq_zero,hd,false_or]

theorem good.zero (U : Fin r → Row ι) (J : Fin r → ι) : good U J 0 := by
  intro a;rw [combi];simp

theorem good.scale {U : Fin r → Row ι} {J : Fin r → ι} {Q : Row ι}
    (hq : good U J Q) (d : Poly) : good U J (d • Q) := by
  by_cases h : d = 0
  · rw [h,zero_smul];exact zero _ _
  · exact (scale_iff h).mpr hq

theorem good.sub {U : Fin r → Row ι} {J : Fin r → ι} {Q R : Row ι}
    (hq : good U J Q) (hr : good U J R) : good U J (Q-R) := by
  simpa only [neg_smul,one_smul,sub_eq_add_neg] using hq.add (hr.scale (-1))

theorem good.sigma {α : Type} {U : Fin r → Row ι} {J : Fin r → ι}
    {Q : α → Row ι} (s : Finset α) (hq : ∀ i, good U J (Q i)) :
    good U J (∑ i ∈ s, Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty];exact zero _ _
  | insert a s ha ih => rw [sum_insert ha];exact (hq a).add ih

#print axioms old
#print axioms combi
#print axioms good.scale_iff
end
end E68.Coupled
