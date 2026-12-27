import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Polynomial.BigOperators
open Polynomial Finset

/-! 次数低于特征时，对数导数相同的非零多项式成比例。 -/
namespace Erdos1107.SmallWronskian
noncomputable section
variable {K : Type*} [Field K] {p : ℕ} [CharP K p]

theorem degree_zero {A : K[X]} (h : A ∣ derivative A) (hp : A.natDegree < p) :
    A.natDegree = 0 := by
  by_contra hn
  have hd : derivative A = 0 := by
    by_contra hh
    exact (natDegree_derivative_lt hn).not_ge (natDegree_le_of_dvd h hh)
  have ha : A ≠ 0 := fun ha => hn (by rw [ha,natDegree_zero])
  have hk := congrArg (fun f : K[X] => f.coeff (A.natDegree-1)) hd
  rw [coeff_derivative,coeff_zero,← Nat.cast_succ,Nat.succ_eq_add_one,
    Nat.sub_add_cancel (Nat.pos_of_ne_zero hn),coeff_natDegree] at hk
  have hz := (mul_eq_zero.mp hk).resolve_left (leadingCoeff_ne_zero.mpr ha)
  exact hp.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ((CharP.cast_eq_zero_iff K p _).mp hz))

theorem proportional {A B : K[X]} (ha : A ≠ 0) (hb : B ≠ 0)
    (hA : A.natDegree < p) (hB : B.natDegree < p)
    (h : derivative A * B = A * derivative B) :
    ∃ c : K, c ≠ 0 ∧ A = C c * B := by
  obtain ⟨a,b,t,hc,ht,hu⟩ := UniqueFactorizationMonoid.exists_reduced_factors A ha B
  subst A B
  have ht0 := left_ne_zero_of_mul ha
  have ha0 := right_ne_zero_of_mul ha
  have hb0 := right_ne_zero_of_mul hb
  rw [natDegree_mul ht0 ha0] at hA
  rw [natDegree_mul ht0 hb0] at hB
  have hh : derivative a * b = a * derivative b := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ht0)
    rw [derivative_mul,derivative_mul] at h
    linear_combination h
  have h1 : a ∣ derivative a :=
    hc.dvd_of_dvd_mul_right (hh.symm ▸ dvd_mul_right _ _)
  have h2 : b ∣ derivative b :=
    hc.symm.dvd_of_dvd_mul_left (hh ▸ dvd_mul_left _ _)
  obtain ⟨x,hx⟩ : ∃ x, a = C x :=
    ⟨_,eq_C_of_natDegree_eq_zero (degree_zero (p:=p) h1 (by omega))⟩
  obtain ⟨y,hy⟩ : ∃ y, b = C y :=
    ⟨_,eq_C_of_natDegree_eq_zero (degree_zero (p:=p) h2 (by omega))⟩
  subst a b
  have hx : x ≠ 0 := fun h => ha0 (by rw [h,map_zero])
  have hy : y ≠ 0 := fun h => hb0 (by rw [h,map_zero])
  refine ⟨x/y,div_ne_zero hx hy,?_⟩
  rw [← mul_assoc,mul_comm (C _),mul_assoc,← map_mul,div_mul_cancel₀ _ hy]

theorem rational_square {V g q : K[X]} (hg : g ≠ 0) {c : K}
    (h : q*g^2 = C c * V^2) :
    ∃ w : K[X], q = C c * w^2 := by
  obtain ⟨b,a,t,hc,ht,hu⟩ := UniqueFactorizationMonoid.exists_reduced_factors g hg V
  subst g V
  have ht0 := left_ne_zero_of_mul hg
  have hh : q*b^2 = C c*a^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ht0)
    linear_combination h
  by_cases he : c=0
  · rw [he,map_zero,zero_mul] at hh
    have hq := (mul_eq_zero.mp hh).resolve_right (pow_ne_zero 2 (right_ne_zero_of_mul hg))
    exact ⟨0, by simp [hq]⟩
  have hc0 : IsUnit (C c) := (isUnit_iff_ne_zero.mpr he).map C
  have hd : b ∣ a^2 := (hc0.dvd_mul_left).mp
    (by rw [← hh, sq]; exact dvd_mul_of_dvd_right (dvd_mul_right b b) _)
  have hba : b ∣ a := hc.dvd_of_dvd_mul_left (by rwa [← sq])
  obtain ⟨w,rfl⟩ := hba
  refine ⟨w,mul_right_cancel₀ (pow_ne_zero 2 (right_ne_zero_of_mul hg)) ?_⟩
  linear_combination hh

#print axioms degree_zero
#print axioms proportional
#print axioms rational_square
end
end Erdos1107.SmallWronskian
