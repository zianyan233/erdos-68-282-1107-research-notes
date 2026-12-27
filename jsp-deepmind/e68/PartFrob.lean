import PartDiagonal
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.NumberTheory.Basic
import Mathlib.Algebra.CharP.Lemmas

namespace E68.Part
open Finset MvPolynomial
noncomputable section
set_option maxHeartbeats 1100000

theorem frob1 {p : ℕ} (hp : p.Prime) {σ : Type} (s : Finset σ) :
    (p:MvPolynomial σ ℤ) ∣ (∑ i ∈ s,X i)^p - expand p (∑ i ∈ s,X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.ne_zero]
  | @insert i s hi ih =>
    rw [sum_insert hi,map_add,expand_X]
    obtain ⟨t,ht⟩ := exists_add_pow_prime_eq hp (X i : MvPolynomial σ ℤ) (∑ j ∈ s,X j)
    obtain ⟨y,hy⟩ := ih
    refine ⟨y+X i*(∑ j ∈ s,X j)*t,?_⟩
    rw [ht]
    linear_combination hy

theorem frob_lift {p k n : ℕ} (hp : p.Prime) (hn : p^k ∣ n)
    {σ : Type} (s : Finset σ) :
    (p:MvPolynomial σ ℤ)^(k+1) ∣
      (∑ i ∈ s,X i)^(p*n) - expand p ((∑ i ∈ s,X i)^n) := by
  obtain ⟨a,rfl⟩ := hn
  rw [pow_mul,map_pow,pow_mul (_^p),pow_mul (expand p _)]
  exact (dvd_sub_pow_of_dvd_sub (frob1 hp s) k).trans (sub_dvd_pow_sub_pow ..)

theorem frob_coeff {p k n : ℕ} (hp : p.Prime) (hn : p^k ∣ n)
    {σ : Type} [Fintype σ] (d : σ →₀ ℕ) :
    (p:ℤ)^(k+1) ∣
      (((∑ i,X i : MvPolynomial σ ℤ)^(p*n)).coeff d -
       (expand p ((∑ i,X i : MvPolynomial σ ℤ)^n)).coeff d) := by
  obtain ⟨a,ha⟩ := frob_lift hp hn (univ : Finset σ)
  rw [← coeff_sub,ha,← C_eq_natCast,← map_pow,coeff_C_mul]
  exact dvd_mul_right _ _

theorem coeff_multi {σ : Type} [Fintype σ] (d : σ →₀ ℕ) :
    ((∑ i,X i : MvPolynomial σ ℤ)^(∑ i,d i)).coeff d = Nat.multinomial univ d := by
  rw [coeff_sum_X_pow_of_fintype,
    Finsupp.sum_of_support_subset _ (subset_univ d.support) _ (by simp),
    Finsupp.multinomial_eq_of_support_subset (subset_univ d.support)]
  simp

theorem mult_cong {p k : ℕ} (hp : p.Prime) {σ : Type} [Fintype σ] (f : σ → ℕ)
    (hn : p^k ∣ ∑ i,f i) :
    (p:ℤ)^(k+1) ∣
      (Nat.multinomial univ (fun i => p*f i):ℤ) - Nat.multinomial univ f := by
  let d := Finsupp.equivFunOnFinite.symm f
  have hh : ∑ i,(p • d) i = p*(∑ i,f i) := by
    rw [mul_sum];apply sum_congr rfl
    intro i _
    rw [Finsupp.smul_apply,smul_eq_mul];rfl
  have hf := frob_coeff hp hn (p • d)
  rw [← hh,coeff_multi,coeff_expand_smul _ hp.ne_zero,
    show (∑ i,f i) = ∑ i,d i from rfl,coeff_multi] at hf
  have he : ⇑(p • d) = fun i => p*f i := by
    funext i;rw [Finsupp.smul_apply,smul_eq_mul];rfl
  rw [he] at hf
  exact hf

theorem mult_kill {p k n : ℕ} (hp : p.Prime) (hn : p^k ∣ n)
    {σ : Type} [Fintype σ] (f : σ → ℕ) (he : ∑ i,f i = p*n)
    {i : σ} (hi : ¬p ∣ f i) :
    (p:ℤ)^(k+1) ∣ (Nat.multinomial univ f:ℤ) := by
  let d := Finsupp.equivFunOnFinite.symm f
  have hf := frob_coeff hp hn d
  rw [coeff_expand_of_not_dvd _ (show ¬p ∣ d i from hi),sub_zero,
    ← he,show (∑ i,f i) = ∑ i,d i from rfl,coeff_multi] at hf
  exact hf

end
#print axioms frob_lift
#print axioms mult_cong
#print axioms mult_kill
end E68.Part
