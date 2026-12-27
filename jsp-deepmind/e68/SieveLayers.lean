import SieveBound
namespace E68.Sieve
open Finset Real E68.Phase
noncomputable section
set_option maxHeartbeats 1500000
variable {m K : ℕ}

theorem Apos (hm : 3 ≤ m) : 0 < base m := by linarith [base_large (show 2 ≤ m by omega)]

theorem sum_range_eq (m K : ℕ) : ∑ i : Fin K, x m i = ∑ i ∈ range K, x m i :=
  Fin.sum_univ_eq_sum_range (x m) K

theorem small_tail (hm : 3 ≤ m) (j : ℕ) : y m j ≤ 2/base m^(j+1) :=
  ((y_tape (by omega : 2 ≤ m)).high j).trans
    (div_le_div_of_nonneg_right (cap_le hm) (pow_nonneg (Apos hm).le _))

theorem sum_le (hm : 3 ≤ m) (K : ℕ) : ∑ i : Fin K, x m i ≤ 2/base m := by
  have h1 := split_x (by omega : 2 ≤ m) K
  have h2 := split_x (by omega : 2 ≤ m) 0
  have hp := (y_tape (by omega : 2 ≤ m)).pos K
  have h3 := small_tail hm 0
  simp only [range_zero,sum_empty,add_zero,zero_add,pow_one] at h2 h3
  rw [sum_range_eq]
  linarith

def spec (hm : 3 ≤ m) (K : ℕ) : Params (Fin K) where
  f := fun i => x m i
  h := fun i => 4/base m^2 + K*x m i/base m
  s := 1 / (base m^K)^2
  hp := by
    intro i
    have := Apos hm
    have hh := (x_tape (by omega : 2 ≤ m)).pos i
    positivity
  sp := by have := Apos hm;positivity

theorem weights (hm : 3 ≤ m) (K : ℕ) :
    ∑ i, (spec hm K).h i ≤ 6*K/base m^2 := by
  simp only [spec,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ←sum_div,←mul_sum]
  have := Apos hm
  apply le_trans (add_le_add_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sum_le hm K) (by positivity)) this.le) _)
  exact le_of_eq (by ring)

theorem tiny (hm : 3 ≤ m) (hk : 0 < K) :
    (spec hm K).s ≤ 1/(K:ℝ) := by
  have hA := base_large (show 2 ≤ m by omega)
  have hp : (K:ℝ) ≤ (2:ℝ)^K := by exact_mod_cast (Nat.lt_two_pow_self (n:=K)).le
  have he : (2:ℝ)^K ≤ base m^K := pow_le_pow_left₀ (by norm_num) hA _
  have hv : (1:ℝ) ≤ base m^K := one_le_pow₀ (by linarith)
  exact one_div_le_one_div_of_le (by positivity) ((hp.trans he).trans (by nlinarith))

theorem sharp (hm : 3 ≤ m) (hk : 0 < K) : (spec hm K).alpha ≤ 3/(K:ℝ) := by
  have hA := Apos hm
  have hk' : (0:ℝ) < K := by positivity
  have h (i : Fin K) : (spec hm K).f i ^ 2 / (spec hm K).h i ≤
      base m/K * x m i := by
    have h1 := (x_tape (by omega : 2 ≤ m)).pos i
    rw [div_le_iff₀ ((spec hm K).hp _)]
    simp only [spec,mul_add]
    have he : base m/K * x m i * (K*x m i/base m) = (x m i)^2 := by field_simp
    rw [he]
    exact le_add_of_nonneg_left (by positivity)
  rw [Params.alpha]
  apply le_trans (add_le_add (tiny hm hk) (sum_le_sum fun i _ => h i))
  rw [←mul_sum]
  apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (sum_le hm K)
    (by positivity : 0 ≤ base m/K)) _)
  exact le_of_eq (by field_simp;ring)

#print axioms weights
#print axioms sharp
end
end E68.Sieve
