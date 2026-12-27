import LaneOriginal
import Mathlib.RingTheory.Coprime.Lemmas
namespace E68.Lane
open Finset E68.Vert Polynomial
noncomputable section
set_option maxHeartbeats 1450000
variable {R : ℤ} {Q n : ℕ} {r E : ℝ} {P : Polynomial ℤ}

theorem mul_read (he : (R:ℝ) = Q*r) (P : Polynomial ℤ) :
    (↑(∑ i ∈ range (P.natDegree+1), (Q:ℤ)^(P.natDegree-i) * P.coeff i * R^i):ℝ) =
      (Q:ℝ)^P.natDegree * plug r P := by
  have hv : plug r P = ∑ i ∈ range (P.natDegree+1), (P.coeff i:ℝ)*r^i := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow,map_sum]
    apply sum_congr rfl
    intro i _
    rw [C_mul_X_pow_eq_monomial]
    simp [plug,eval₂_monomial]
  rw [hv,Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  push_cast
  rw [he,mul_pow]
  have hh : (Q:ℝ)^(P.natDegree-i)*Q^i = Q^P.natDegree := by
    rw [←pow_add,Nat.sub_add_cancel (by simpa using hi)]
  linarith only [congrArg (fun w : ℝ => (P.coeff i:ℝ) * r^i * w) hh]

theorem root_dvd (he : (R:ℝ) = Q*r) (hc : IsCoprime (Q:ℤ) R)
    (hr : plug r P = 0) (hn : P.natDegree = n) : (Q:ℤ) ∣ P.coeff n := by
  have hv := mul_read he P
  rw [hn,hr,mul_zero,Int.cast_eq_zero,sum_range_succ,Nat.sub_self,pow_zero,one_mul,
    add_eq_zero_iff_eq_neg'] at hv
  apply hc.pow_right.dvd_of_dvd_mul_right
  rw [hv,dvd_neg]
  apply Finset.dvd_sum
  intro i hi
  apply dvd_mul_of_dvd_left
  apply dvd_mul_of_dvd_left
  exact dvd_pow_self _ (by have h := mem_range.mp hi;omega)

theorem root_split (h : Q ≠ 0) (he : (R:ℝ) = Q*r) (hc : IsCoprime (Q:ℤ) R)
    (hp : |plug r P| ≤ E) (hn : P.natDegree = n) :
    1 ≤ (Q:ℝ)^n * E ∨ (Q:ℤ) ∣ P.coeff n := by
  obtain ⟨y,hy⟩ := lift_eval he P
  rw [hn] at hy
  by_cases h0 : plug r P = 0
  · exact Or.inr (root_dvd he hc h0 hn)
  left
  have ht : 0 < (Q:ℝ)^n := by positivity
  have hh : y ≠ 0 := by
    intro h1
    rw [h1,Int.cast_zero] at hy
    exact (mul_ne_zero ht.ne' h0) hy.symm
  have hu : (1:ℝ) ≤ |(y:ℝ)| := by exact_mod_cast Int.one_le_abs hh
  rw [hy,abs_mul,abs_of_pos ht] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left hp ht.le)

#print axioms root_dvd
#print axioms root_split
end
end E68.Lane
