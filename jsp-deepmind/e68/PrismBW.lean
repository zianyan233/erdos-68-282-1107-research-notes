import PrismSeries
namespace E68.Prism
open E68.Coupled Polynomial
noncomputable section
set_option maxHeartbeats 1200000

def sb (n : ℕ) : Series :=
  PowerSeries.mk (fun j => if j%2=0 then ec n (j/2)^2 else 0)
def sw (n : ℕ) : Series :=
  PowerSeries.mk (fun j => if j%2=0 then 0 else ec n (j/2)*ec n (j/2+1))
theorem sb_even (n t : ℕ) : PowerSeries.coeff (2*t) (sb n) = ec n t^2 := by
  rw [sb,PowerSeries.coeff_mk,ite_eq_left (by omega),show 2*t/2=t by omega]
theorem sb_odd (n t : ℕ) : PowerSeries.coeff (2*t+1) (sb n) = 0 := by
  rw [sb,PowerSeries.coeff_mk,ite_eq_right (by omega)]
theorem sw_even (n t : ℕ) : PowerSeries.coeff (2*t) (sw n) = 0 := by
  rw [sw,PowerSeries.coeff_mk,ite_eq_left (by omega)]
theorem sw_odd (n t : ℕ) :
    PowerSeries.coeff (2*t+1) (sw n) = ec n t * ec n (t+1) := by
  rw [sw,PowerSeries.coeff_mk,ite_eq_right (by omega),show (2*t+1)/2=t by omega]
theorem sb_zero (n : ℕ) : PowerSeries.coeff 0 (sb n) = 1 := by
  simpa [ec_zero] using sb_even n 0
theorem sw_zero (n : ℕ) : PowerSeries.coeff 0 (sw n) = 0 := sw_even n 0

theorem sb_step (n : ℕ) :
    δ (sb n) = -(c n:Series)*2*sb n+2*(z*sw n)+2*(c n:Series) := by
  apply PowerSeries.ext
  intro j
  rw [show -(c n:Series)*2*sb n= -(2*((c n:Series)*sb n)) by ring]
  simp only [map_add,map_neg,two_mul,at_δ,c,Polynomial.coe_C,PowerSeries.coeff_C_mul]
  cases j with
  | zero => simp [sb_zero,z]
  | succ j =>
    rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_C,ite_eq_right (by omega)]
    rcases (show ∃ t, j=2*t ∨ j=2*t+1 from ⟨j/2,by omega⟩) with ⟨t,ht|ht⟩
    · rw [ht,sb_odd,sw_even];ring
    · rw [ht,sw_odd,show 2*t+1+1=2*(t+1) by omega,sb_even]
      push_cast
      linear_combination 2*ec n (t+1)*ec_next n t

theorem sw_step (n : ℕ) :
    δ (sw n) = 2*(z*sb n)-(2*(c n:Series)+1)*sw n := by
  apply PowerSeries.ext
  intro j
  rw [add_mul,mul_assoc 2,one_mul]
  simp only [map_sub,map_add,two_mul,at_δ,c,Polynomial.coe_C,PowerSeries.coeff_C_mul]
  cases j with
  | zero => simp [sw_zero,z]
  | succ j =>
    rw [PowerSeries.coeff_succ_X_mul]
    rcases (show ∃ t, j=2*t ∨ j=2*t+1 from ⟨j/2,by omega⟩) with ⟨t,ht|ht⟩
    · rw [ht,sw_odd,sb_even]
      push_cast
      linear_combination 2*ec n t*ec_next n t
    · rw [ht,sb_odd,show 2*t+1+1=2*(t+1) by omega,sw_even];ring

end
#print axioms sb_step
#print axioms sw_step
end E68.Prism
