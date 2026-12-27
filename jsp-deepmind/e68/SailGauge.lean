import SailShort
namespace E68.Sail
open E68.Coupled E68.Prism Polynomial
noncomputable section
set_option maxHeartbeats 1800000

def fact (n : ℕ) : Series := kC n.factorial

theorem ec_move (n j : ℕ) : ec (n+1) j = (n+1:ℚ)*ec n (j+1) := by
  rw [ec,ec,show n+1+j=n+(j+1) by omega,Nat.factorial_succ]
  push_cast;ring

theorem se_move (n : ℕ) : z*se (n+1) = (c (n+1):Series)*(se n-1) := by
  apply PowerSeries.ext
  intro m
  rw [c,Polynomial.coe_C,PowerSeries.coeff_C_mul,map_sub]
  cases m with
  | zero => simp [z,se_at,ec_zero]
  | succ i => rw [PowerSeries.coeff_succ_X_mul,se_at,se_at,ec_move];simp

theorem sb_move (n : ℕ) : z^2*sb (n+1) = (c (n+1):Series)^2*(sb n-1) := by
  apply PowerSeries.ext
  intro m
  rw [c,Polynomial.coe_C,←map_pow,PowerSeries.coeff_C_mul,map_sub,sq z,mul_assoc]
  rcases m with _|_|m
  · simp [z,sb_zero]
  · simp [z,show PowerSeries.coeff 1 (sb n)=0 from sb_odd n 0]
  · rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_succ_X_mul]
    rcases (show ∃ j, m=2*j ∨ m=2*j+1 from ⟨m/2,by omega⟩) with ⟨j,hj|hj⟩
    · rw [hj,sb_even,show 2*j+1+1=2*(j+1) by omega,sb_even,ec_move]
      simp [mul_pow]
    · rw [hj,sb_odd,show 2*j+1+1+1=2*(j+1)+1 by omega,sb_odd]
      simp

theorem sw_move (n : ℕ) : z^2*sw (n+1) = (c (n+1):Series)^2*sw n-(c (n+1):Series)*z := by
  apply PowerSeries.ext
  intro m
  rw [c,Polynomial.coe_C,←map_pow,map_sub,PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,
    sq z,mul_assoc]
  rcases m with _|_|m
  · simp [z,sw_zero]
  · rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_zero_X_mul,
      show PowerSeries.coeff 1 (sw n)=ec n 0 * ec n 1 from sw_odd n 0]
    have he := ec_next n 0
    rw [ec_zero] at he
    simp [z,ec_zero]
    linear_combination -((n:ℚ)+1)*he
  · rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_succ_X_mul]
    rcases (show ∃ j, m=2*j ∨ m=2*j+1 from ⟨m/2,by omega⟩) with ⟨j,hj|hj⟩
    · rw [hj,sw_even,show 2*j+1+1=2*(j+1) by omega,sw_even];simp [z,PowerSeries.coeff_X]
    · rw [hj,sw_odd,show 2*j+1+1+1=2*(j+1)+1 by omega,sw_odd,ec_move,ec_move]
      simp [z,PowerSeries.coeff_X];ring

theorem fact_move (n : ℕ) : fact (n+1) = (c (n+1):Series)*fact n := by
  rw [fact,fact,c,Polynomial.coe_C,Nat.factorial_succ,Nat.cast_mul,map_mul]

theorem gauge_e (n : ℕ) : z^n*se n = (ce n:Series)+fact n*se 0 := by
  induction n with
  | zero => simp [ce,fact,kC]
  | succ n ih =>
    rw [pow_succ,mul_assoc,se_move,ce,Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_pow,
      Polynomial.coe_X,fact_move]
    change z^n*((c (n+1):Series)*(se n-1)) = _*((ce n:Series)-z^n)+_*_
    linear_combination (c (n+1):Series)*ih

theorem gauge_b (n : ℕ) : z^(2*n)*sb n = (cb n:Series)+fact n^2*sb 0 := by
  induction n with
  | zero => simp [cb,fact,kC]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega,pow_add,mul_assoc,sb_move,cb,Polynomial.coe_mul,
      Polynomial.coe_sub,Polynomial.coe_pow,Polynomial.coe_pow,Polynomial.coe_X,fact_move]
    change z^(2*n)*((c (n+1):Series)^2*(sb n-1)) = _*((cb n:Series)-z^(2*n))+_*_
    linear_combination (c (n+1):Series)^2 * ih

theorem gauge_w (n : ℕ) : z^(2*n)*sw n = (cw n:Series)+fact n^2*sw 0 := by
  induction n with
  | zero => simp [cw,fact,kC]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega,pow_add,mul_assoc,sw_move,cw,Polynomial.coe_sub,
      Polynomial.coe_mul,Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_pow,Polynomial.coe_X,
      fact_move]
    change z^(2*n)*(_-_*z) = _-_*z^(2*n+1)+_*_
    rw [pow_succ]
    linear_combination (c (n+1):Series)^2 * ih

end
#print axioms gauge_e
#print axioms gauge_b
#print axioms gauge_w
end E68.Sail
