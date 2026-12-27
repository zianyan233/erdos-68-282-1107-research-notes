import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! BR：任意列数的多项式 Wronskian 非退化，及伴随矩阵外积节省。 -/
namespace Erdos1107.Wronski
noncomputable section
open Polynomial Matrix Finset

theorem save {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [CommRing R] (M A : Matrix ι ι R) (B : Matrix ι κ R)
    (C : Matrix κ ι R) (D : Matrix κ κ R) :
    (fromBlocks (M.adjugate*A) (M.adjugate*B) C D).det =
      M.det^(Fintype.card ι - 1) * (fromBlocks A B C D).det := by
  have he : fromBlocks (M.adjugate*A) (M.adjugate*B) C D =
      fromBlocks M.adjugate 0 0 (1 : Matrix κ κ R) * fromBlocks A B C D := by
    rw [fromBlocks_multiply]
    simp
  rw [he,det_mul,det_fromBlocks_zero₂₁,det_adjugate,det_one,mul_one]

variable {K : Type*} [Field K] [CharZero K]

theorem rigid {a b : K[X]} (h : derivative a * b = a * derivative b)
    {t : K} (ht : b.eval t ≠ 0) (ha : a.eval t = 0) : a=0 := by
  by_contra hn
  have hder : derivative a ≠ 0 := by
    intro hd
    have he := eq_C_of_derivative_eq_zero hd
    rw [he,eval_C] at ha
    rw [ha,map_zero] at he
    exact hn he
  have hb : b≠0 := fun he => ht (by simp [he])
  have hp := mul_ne_zero hder hb
  have hp' : a * derivative b ≠ 0 := h ▸ hp
  have hc := congrArg (rootMultiplicity t) h
  rw [rootMultiplicity_mul hp,rootMultiplicity_mul hp',
      derivative_rootMultiplicity_of_root (show a.IsRoot t from ha),
      rootMultiplicity_eq_zero (show ¬ b.IsRoot t from ht)] at hc
  have : 0 < a.rootMultiplicity t := (rootMultiplicity_pos hn).mpr ha
  omega

theorem proportional {a b : K[X]} (h : derivative a * b = a * derivative b)
    {t : K} (ht : b.eval t ≠ 0) :
    C (b.eval t)*a=C (a.eval t)*b := by
  apply sub_eq_zero.mp
  apply rigid (b:=b) _ ht
  · simp [eval_mul]; ring
  · rw [map_sub,derivative_C_mul,derivative_C_mul]
    linear_combination C (b.eval t)*h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- 反复微分并消掉一个支撑位置，直至只余常数线性关系。 -/
theorem no_kernel (f : ι → K[X]) (hi : LinearIndependent K f)
    (s : Finset ι) (w : ι → K[X]) (hs : ∀ i, i∉s → w i=0)
    (h : ∀ l : ℕ, l<s.card → ∑ i, (derivative^[l] (f i))*w i = 0) : w=0 := by
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    by_contra hw
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
    change w j ≠ 0 at hj
    have hjs : j∈s := by_contra fun h' => hj (hs j h')
    let v := fun i => derivative (w i)*w j - w i*derivative (w j)
    have hv : v=0 := by
      apply ih (s.erase j) (erase_ssubset hjs)
      · intro i hi'
        by_cases he : i=j
        · simp [v,he,mul_comm]
        · simp [v,hs i (fun h' => hi' (mem_erase.mpr ⟨he,h'⟩))]
      intro l hl
      rw [card_erase_of_mem hjs] at hl
      have hd := congrArg derivative (h l (by omega))
      simp only [derivative_sum,derivative_mul,map_zero,sum_add_distrib] at hd
      have he := h (l+1) (by omega)
      simp only [Function.iterate_succ_apply'] at he
      rw [he,zero_add] at hd
      simp only [v,mul_sub,← mul_assoc,sum_sub_distrib,← sum_mul,hd,
        h l (by omega),zero_mul,sub_zero]
    obtain ⟨t,ht⟩ : ∃ t : K, (w j).eval t ≠ 0 := by
      by_contra! hh
      exact hj (Polynomial.funext fun u => (hh u).trans eval_zero.symm)
    have hrel : ∑ i, (w i).eval t • f i = 0 := by
      apply mul_left_cancel₀ hj
      rw [mul_zero,mul_sum]
      have hz := h 0 (card_pos.mpr ⟨j,hjs⟩)
      rw [← mul_zero (C ((w j).eval t)),← hz,mul_sum]
      apply sum_congr rfl
      intro i _
      have hvi : derivative (w i) * w j = w i * derivative (w j) :=
        sub_eq_zero.mp (congrFun hv i)
      rw [Polynomial.smul_eq_C_mul]
      simp only [Function.iterate_zero_apply]
      linear_combination -f i * proportional hvi ht
    exact ht (Fintype.linearIndependent_iff.mp hi _ hrel j)

def jet {k : ℕ} (f : Fin k → K[X]) : Matrix (Fin k) (Fin k) K[X] :=
  Matrix.of fun l i => derivative^[l.val] (f i)

theorem det_ne {k : ℕ} {f : Fin k → K[X]} (hi : LinearIndependent K f) :
    (jet f).det ≠ 0 := by
  intro he
  obtain ⟨w,hw,hw'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  apply hw
  apply no_kernel f hi univ w (by simp)
  intro l hl
  simp only [card_univ,Fintype.card_fin] at hl
  exact congrFun hw' ⟨l,hl⟩

#print axioms save
#print axioms rigid
#print axioms proportional
#print axioms no_kernel
#print axioms det_ne
end
end Erdos1107.Wronski
