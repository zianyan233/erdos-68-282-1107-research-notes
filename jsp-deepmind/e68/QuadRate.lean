import QuadSwitch
import Mathlib.Analysis.SpecificLimits.Normed
namespace E68.Quad
open E68.Differences Real Filter Topology
noncomputable section
set_option maxHeartbeats 950000

theorem fact_floor (n : ℕ) : ((n:ℝ)/3)^n ≤ (n.factorial:ℝ) := by
  have h0 := Real.pow_div_factorial_le_exp n (Nat.cast_nonneg (α:=ℝ) n) n
  rw [div_le_iff₀ (by positivity),show (n:ℝ) = (n:ℝ)*1 from (mul_one _).symm,
    Real.exp_nat_mul,mul_one] at h0
  rw [div_pow,div_le_iff₀ (by positivity),mul_comm]
  exact h0.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) exp_one_lt_three.le n) (by positivity))

theorem fact_ceil_aux {n : ℕ} (hn : 1 ≤ n) :
    exp 1 ^ n * n.factorial ≤ exp 1 * (n:ℝ)^(n+1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have he : (n:ℝ)/(n+1) ≤ exp (-1/(↑n+1)) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      field_simp
      linarith
    have hb : exp 1 * (n:ℝ)^(n+1) ≤ ((n:ℝ)+1)^(n+1) := by
      have hh := pow_le_pow_left₀ (by positivity) he (n+1)
      rw [div_pow,← Real.exp_nat_mul,Nat.cast_add,Nat.cast_one,
        show ((n:ℝ)+1)*(-1/(↑n+1))= -1 by field_simp,
        Real.exp_neg,div_le_iff₀ (by positivity),← div_eq_inv_mul] at hh
      rw [le_div_iff₀ (by positivity),mul_comm] at hh
      exact hh
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ _ (n+1),
      pow_succ (exp 1)]
    nlinarith only [mul_le_mul_of_nonneg_right (ih.trans hb) (show 0 ≤ exp 1*((n:ℝ)+1) by positivity)]

theorem fact_ceil {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial:ℝ) ≤ 3*n*((3*(n:ℝ))/8)^n := by
  have hx : (8:ℝ)/3 < exp 1 := by linarith [Real.exp_one_gt_d9]
  have hb : ((8:ℝ)/3)^n*n.factorial ≤ 3*(n:ℝ)^(n+1) :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hx.le n)
      (by positivity)).trans ((fact_ceil_aux hn).trans
        (mul_le_mul_of_nonneg_right exp_one_lt_three.le (by positivity)))
  rw [show 3*(n:ℝ)/8 = n/(8/3:ℝ) by ring,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  rw [pow_succ] at hb
  linarith

theorem F_rate {n h : ℕ} (hn : 1 ≤ n) (hh : 4*h ≤ n*n) :
    (3/5:ℝ)^n ≤ F n h * n.factorial := by
  have hg : exp (1/2) ≤ 5/3 := by
    have ht : exp (1/2)*exp (1/2) < 2.7182818286 := by
      rw [←exp_add,show (1:ℝ)/2+1/2=1 by norm_num]
      exact exp_one_lt_d9
    nlinarith
  have he : (3:ℝ)/5 ≤ exp (-(1/2)) := by
    rw [exp_neg, ← one_div,le_div_iff₀ (by positivity)]
    linarith
  have hu := pow_le_pow_left₀ (by norm_num) he n
  rw [← exp_nat_mul,show (n:ℝ)*-(1/2) = -(n:ℝ)/2 by ring] at hu
  refine hu.trans ?_
  have hl := F_exp hn hh
  unfold f at hl
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)] at hl
  exact hl

theorem scale_gap {n h : ℕ} (hn : 70 ≤ n) (hh : 64*h ≤ n*n) :
    2*(n:ℝ) * ((n:ℝ)+h+1)^n < (n.factorial:ℝ)^2 := by
  have hn' : (70:ℝ) ≤ n := by exact_mod_cast hn
  have hh' : 64*(h:ℝ) ≤ (n:ℝ)*n := by exact_mod_cast hh
  have hs : 3*((n:ℝ)+h+1) ≤ ((n:ℝ)/3)^2 := by nlinarith
  have ht : 2*n < 3^n := by
    clear hn hh hn' hh' hs
    induction n with
    | zero => decide
    | succ k ih =>
      rw [pow_succ]
      by_cases hk : k = 0
      · subst k; decide
      omega
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right (show 2*(n:ℝ) < (3:ℝ)^n by exact_mod_cast ht)
    (by positivity : 0 < ((n:ℝ)+h+1)^n)) ?_
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) hs n).trans ?_
  rw [← pow_mul,Nat.mul_comm, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (fact_floor n) 2

theorem scale_top :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, n*n ≤ 25*h/6 → 4*h ≤ n*n →
      4*(h:ℝ)*(n.factorial:ℝ)^2 < (3/5:ℝ)^n * (h:ℝ)^n := by
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 4
      (by norm_num : (0:ℝ) ≤ 125/128) (by norm_num)
  filter_upwards [eventually_ge_atTop 1,ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/9))]
      with n hn hx
  intro h hlo hhi
  have h1 : (n:ℝ)*n*6 ≤ 25*h := by
    exact_mod_cast (Nat.le_div_iff_mul_le (by decide : 0 < 6)).mp hlo
  have h2 : 4*(h:ℝ) ≤ (n:ℝ)*n := by exact_mod_cast hhi
  have h3 : (3*(n:ℝ)/8)^2 ≤ 125/128*(3/5)*(h:ℝ) := by linarith
  have h4 : 9*(n:ℝ)^4*(125/128:ℝ)^n < 1 := by
    change (n:ℝ)^4*(125/128:ℝ)^n < 1/9 at hx
    linarith
  have h5 : 0 < h := by
    have hn' : 1 ≤ n*n := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  refine lt_of_le_of_lt (mul_le_mul h2 (pow_le_pow_left₀ (by positivity) (fact_ceil hn) 2)
    (sq_nonneg _) (by positivity)) ?_
  rw [mul_pow,←pow_mul, Nat.mul_comm n 2,pow_mul, ← mul_assoc]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3 n)
    (by positivity)) ?_
  rw [mul_pow,mul_pow,mul_pow]
  nlinarith only [mul_lt_mul_of_pos_right h4 (by positivity : 0 < (3/5:ℝ)^n * (h:ℝ)^n)]

end
#print axioms fact_floor
#print axioms fact_ceil
#print axioms scale_gap
#print axioms scale_top
end E68.Quad
