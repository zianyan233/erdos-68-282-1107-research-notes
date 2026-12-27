import NormLower
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

namespace E68.Normalize
open Polynomial Finset
set_option maxHeartbeats 825000

def ht (P : ℤ[X]) (R : ℤ) := ∀ i : ℕ, |P.coeff i| ≤ R
noncomputable def len (P : ℤ[X]) : ℤ := ∑ i ∈ range (P.natDegree+1), |P.coeff i|

theorem ht.nn {P : ℤ[X]} {R : ℤ} (h : ht P R) : 0 ≤ R := (abs_nonneg _).trans (h 0)

theorem ht.mul {P U : ℤ[X]} {R T : ℤ} (h : ht P R) (hU : len U ≤ T) :
    ht (P * U) (R * T) := by
  intro j
  have hn := h.nn
  calc
    _ = |∑ i ∈ range (U.natDegree+1), U.coeff i * (P * X ^ i).coeff j| := by
      conv => lhs; rw [U.as_sum_range_C_mul_X_pow,Finset.mul_sum,finsetSum_coeff]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [mul_left_comm,coeff_C_mul]
    _ ≤ ∑ i ∈ range (U.natDegree+1), |U.coeff i * (P * X ^ i).coeff j| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (U.natDegree+1), R * |U.coeff i| := by
      apply sum_le_sum
      intro i _
      rw [abs_mul,mul_comm,coeff_mul_X_pow']
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      split
      · exact h _
      · simpa only [abs_zero] using hn
    _ = R * len U := by rw [len,Finset.mul_sum]
    _ ≤ R * T := mul_le_mul_of_nonneg_left hU hn

theorem ht.powMul {P U : ℤ[X]} {R T : ℤ} (h : ht P R) (hU : len U ≤ T)
    (t : ℕ) : ht (P * U ^ t) (R * T ^ t) := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    rw [pow_succ,pow_succ,← mul_assoc,← mul_assoc]
    exact ih.mul hU

theorem ht.sub {P Q : ℤ[X]} {R : ℤ} (h : ht P R) (g : ht Q R) :
    ht (P-Q) (2*R) := by
  intro j
  rw [coeff_sub,two_mul]
  exact (abs_sub _ _).trans (add_le_add (h j) (g j))

theorem ht.shift {P : ℤ[X]} {R s : ℤ} {d : ℕ} (h : ht P R)
    (hd : P.natDegree ≤ d) (hs : 1 ≤ s) :
    ht (taylor s P) (R * 4 ^ d * s ^ d) := by
  intro j
  have hn := h.nn
  have hs0 : 0 ≤ s := by omega
  calc
    _ = |∑ i ∈ range (d+1), P.coeff i * (s ^ (i-j) * (i.choose j:ℤ))| := by
      conv => lhs; rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd),map_sum,finsetSum_coeff]
      simp only [taylor_mul,taylor_C,taylor_X_pow,coeff_C_mul,coeff_X_add_C_pow]
    _ ≤ ∑ i ∈ range (d+1), |P.coeff i * (s ^ (i-j) * (i.choose j:ℤ))| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range (d+1), R * (s^d * 2^d) := by
      apply sum_le_sum
      intro i hi
      have hid := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [abs_mul,abs_of_nonneg (show 0 ≤ s ^ (i-j) * (i.choose j:ℤ) by positivity)]
      have h1 : (i.choose j:ℤ) ≤ 2^d := by
        exact_mod_cast (Nat.choose_le_two_pow i j).trans (Nat.pow_le_pow_right (by decide) hid)
      gcongr
      · exact h i
      · omega
    _ = ((d:ℤ)+1) * (R * (s^d * 2^d)) := by simp
    _ ≤ (2:ℤ)^d * (R * (s^d * 2^d)) := by
      have hz : (d:ℤ) + 1 ≤ 2^d := by exact_mod_cast Nat.lt_two_pow_self (n := d)
      gcongr
    _ = R * 4 ^ d * s ^ d := by rw [show (4:ℤ) = 2 * 2 by decide,mul_pow];ring

#print axioms ht.powMul
#print axioms ht.shift
end E68.Normalize
