import Mixed
import Mathlib.NumberTheory.Chebyshev

/-! 逐列整数模窗的支撑优化：同时含有 a! 与 (j!)^k 的乘子的精确代价。 -/
namespace E68.Layers
open Nat

private theorem digitSum (l : List ℕ) (b : ℕ) (h : ∀ v ∈ l, v ≤ b) :
    l.sum ≤ b * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons,List.length_cons,Nat.mul_succ,add_comm x]
    exact Nat.add_le_add (ih fun v hv => h v (by simp [hv])) (h _ (by simp))

theorem legendreTight {p j : ℕ} (hp : p.Prime) (hj : p ≤ j) :
    j ≤ (p-1) * ((j.factorial*lcmUpto j^2).factorization p) := by
  have hp2 := hp.two_le
  have hj' : j ≠ 0 := by omega
  have hl : 1 ≤ log p j := by
    have hu := Nat.log_mono_right (b:=p) hj
    have he : log p p = 1 := by simpa only [pow_one] using Nat.log_pow hp.one_lt 1
    exact he.ge.trans hu
  have hs : (p.digits j).sum ≤ (p-1)*(2*log p j) := by
    refine (digitSum _ (p-1) (fun v hv => Nat.le_sub_one_of_lt
      (Nat.digits_lt_base hp.one_lt hv))).trans ?_
    rw [Nat.length_digits _ _ hp.one_lt hj']
    exact Nat.mul_le_mul_left _ (by omega)
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _)
    (pow_ne_zero _ (Nat.lcmUpto_ne_zero _)), Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply, smul_eq_mul, Nat.factorization_lcmUpto j hp,
    Nat.mul_add, Nat.sub_one_mul_factorization_factorial hp]
  omega

theorem overlapPower (a j k : ℕ) :
    (Nat.gcd a.factorial (j.factorial^k))^j ∣ (j.factorial*lcmUpto j^2)^a := by
  have ha := factorial_ne_zero a
  have hg := Nat.gcd_pos_of_pos_left (j.factorial^k) (Nat.factorial_pos a)
  have ht := Nat.mul_ne_zero (factorial_ne_zero j) (pow_ne_zero 2 (lcmUpto_ne_zero j))
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ hg.ne') (pow_ne_zero _ ht)).mp
  intro p
  rw [Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,Finsupp.smul_apply,
    smul_eq_mul,smul_eq_mul]
  by_cases hp : p.Prime
  · by_cases hj : p ≤ j
    · have hm := (Nat.factorization_le_iff_dvd hg.ne' ha).mpr (Nat.gcd_dvd_left _ _) p
      apply (Nat.mul_le_mul_left j hm).trans
      apply Nat.le_of_mul_le_mul_left _ (by have := hp.two_le; omega : 0 < p-1)
      calc
        _ = j * ((p-1)*a.factorial.factorization p) := by ring
        _ ≤ j * a := Nat.mul_le_mul_left _ (by
          rw [Nat.sub_one_mul_factorization_factorial hp]; exact Nat.sub_le _ _)
        _ ≤ ((p-1)*((j.factorial*lcmUpto j^2).factorization p)) * a :=
          Nat.mul_le_mul_right _ (legendreTight hp hj)
        _ = _ := by ring
    · have hd : ¬ p ∣ Nat.gcd a.factorial (j.factorial^k) :=
        fun h => hj (hp.dvd_factorial.mp (hp.dvd_of_dvd_pow (h.trans (Nat.gcd_dvd_right _ _))))
      rw [Nat.factorization_eq_zero_of_not_dvd hd,mul_zero]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, mul_zero]
    exact Nat.zero_le _

theorem jointCost {a j k M : ℕ} (hM : 0 < M) (ha : a.factorial ∣ M)
    (hj : j.factorial^k ∣ M) :
    (a.factorial * j.factorial^k)^j ≤ M^j * (j.factorial*lcmUpto j^2)^a := by
  rw [← Nat.gcd_mul_lcm, mul_pow, mul_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_of_dvd hM (Nat.lcm_dvd ha hj)) _)
    (Nat.le_of_dvd (Nat.pow_pos (Nat.mul_pos (factorial_pos j)
      (Nat.pow_pos (Nat.lcmUpto_pos _)))) (overlapPower _ _ _))

theorem lcmCost (j : ℕ) :
    Real.log (lcmUpto j) ≤ (Real.log 4 + 4) * j := by
  rw [← Chebyshev.psi_eq_log_lcmUpto]
  exact Chebyshev.psi_le_const_mul_self (by positivity)

#print axioms legendreTight
#print axioms overlapPower
#print axioms jointCost
#print axioms lcmCost
end E68.Layers
