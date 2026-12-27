import FullSlices
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.IntegralNormalization

/-! BQ：移动有理参数不必本身为整。先乘统一首系数，再接 AQ 的剩余类界。 -/
namespace Erdos1107.Curve
open Finset Polynomial

theorem common_scale {t : ℚ} {F : ℤ[X]} {x M : ℤ} (hd : 1 ≤ F.natDegree)
    (h : aeval t F = (algebraMap ℤ ℚ) (M*x)) :
    ∃ k : ℤ, (algebraMap ℤ ℚ) k = F.leadingCoeff • t ∧
      F.integralNormalization.eval k = F.leadingCoeff^(F.natDegree-1)*M*x := by
  have hd' : (C (M*x)).degree < F.degree :=
    lt_of_le_of_lt degree_C_le (natDegree_pos_iff_degree_pos.mp hd)
  have hi := isIntegral_leadingCoeff_smul (F-C (M*x)) t (by rw [map_sub,aeval_C,h,sub_self])
  rw [leadingCoeff_sub_of_degree_lt hd'] at hi
  obtain ⟨k,hk⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  refine ⟨k,hk,?_⟩
  have he := integralNormalization_aeval_smul hd t
  rw [← hk,h,aeval_def,eval₂_at_apply,Algebra.smul_def,←map_mul,←mul_assoc] at he
  exact (IsFractionRing.injective ℤ ℚ) he

theorem normalized_classes {p : ℤ} (hp : Prime p) (b : ℕ)
    {F : ℤ[X]} (hd : 1 ≤ F.natDegree) (s : Finset ℤ)
    (hs : ∀ k ∈ s, p^(F.natDegree*b+1) ∣ F.integralNormalization.eval k)
    (sep : ∀ x ∈ s, ∀ y ∈ s, x≠y → ¬p^(b+1) ∣ y-x) :
    s.card ≤ F.natDegree := by
  have hF : F ≠ 0 := by intro he; simp [he] at hd
  have hu : ¬C p ∣ F.integralNormalization := by
    intro he
    have hv := (C_dvd_iff_dvd_coeff _ _).mp he F.integralNormalization.natDegree
    change p ∣ F.integralNormalization.leadingCoeff at hv
    rw [(monic_integralNormalization hF).leadingCoeff] at hv
    exact hp.not_isUnit (isUnit_of_dvd_one hv)
  exact FullSlices.coset_bound hp b _ _ hu (le_of_eq natDegree_integralNormalization) s hs sep

#print axioms common_scale
#print axioms normalized_classes
end Erdos1107.Curve
