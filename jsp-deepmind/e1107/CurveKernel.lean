import KernelPenalty

/-! BQ：奇赋值素数积是偶 r 坏核的一部分，rad(x)² 整除 xJ(x)。 -/
namespace Erdos1107.Surface
open Nat Finset

def oddKernel (n : ℕ) := supportSize 2 n
def squareFreeSupport (n : ℕ) := ∏ p ∈ n.primeFactors, p

theorem odd_factor {r n : ℕ} (he : 2 ∣ r) : oddKernel n ∣ supportSize r n := by
  unfold oddKernel supportSize bad
  rw [prod_filter, prod_filter]
  apply Finset.prod_dvd_prod_of_dvd
  intro p _
  split
  · rename_i h
    rw [ite_eq_left (show n.factorization p % r ≠ 0 from
      fun h0 => h (mod_eq_zero_of_dvd (dvd_trans he (dvd_of_mod_eq_zero h0))))]
  · exact one_dvd _

theorem odd_cost {r n : ℕ} (he : 2 ∣ r) (hr : 0<r) (hn : 0<n) (hf : Full r n) :
    oddKernel n ^ (r+1) ∣ n := by
  obtain ⟨z,_,e,_⟩ := decomposition hr hn hf
  exact dvd_trans (dvd_trans (pow_dvd_pow_of_dvd (odd_factor he) (r+1)) (penalty r n))
    (show twist r n ∣ n from ⟨z^r, e⟩)

theorem rad_dvd (n : ℕ) : squareFreeSupport n ^ 2 ∣ n * oddKernel n := by
  by_cases hn : n=0
  · simp [hn]
  unfold squareFreeSupport oddKernel supportSize bad
  rw [← prod_pow, prod_filter]
  conv => rhs; lhs; rw [Nat.prod_primeFactors_pow_factorization hn]
  rw [← prod_mul_distrib]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  have h : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by simpa using hp)
  by_cases h₁ : n.factorization p = 1
  · simp [h₁,pow_two]
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

theorem rad_cost {n R : ℕ} (hn : 0<n) (hR : oddKernel n ≤ R) :
    squareFreeSupport n ^ 2 ≤ n * R := by
  have h : 0<oddKernel n := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp =>
    (mem_primeFactors.mp (mem_filter.mp hp).1).1.ne_zero)
  exact le_trans (Nat.le_of_dvd (Nat.mul_pos hn h) (rad_dvd n)) (Nat.mul_le_mul_left _ hR)

#print axioms odd_factor
#print axioms odd_cost
#print axioms rad_dvd
#print axioms rad_cost
end Erdos1107.Surface
