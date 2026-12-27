import SieveBound
namespace E68.Sieve
open Finset Real
noncomputable section
set_option maxHeartbeats 1250000
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def lump (u : ℝ) := exp (π/6*(u+1)^2) * comb (π/12) 0
def rate (d : ℝ) := π/24*d^2

theorem gap (P : Params ι) {k a u d : ℝ} (hk : 1 ≤ k) (hp : P.alpha ≤ 3/k)
    (hd : 0 < d) (he : |a-u| ≤ min 1 (d/2)) (hz : ∀ z : ℤ, d ≤ |u-z|) :
    P.detect a ≤ exp (-rate d*k) * lump |u| := by
  have h1 : |a| ≤ |u|+1 := by
    linarith [abs_sub_abs_le_abs_sub a u,he.trans (min_le_left _ _)]
  have hα : π/3*k ≤ π/P.alpha := by
    rw [le_div_iff₀ P.alpha_pos]
    have := pi_pos
    have hh : P.alpha*k ≤ 3 := (le_div_iff₀ (by linarith : 0<k)).mp hp
    nlinarith
  have h (z : ℤ) :
      tooth (π/P.alpha) a z ≤ exp (-rate d*k) * exp (π/6*(|u|+1)^2)*tooth (π/12) 0 z := by
    have hd' : d/2 ≤ |a-z| := by
      linarith [hz z,abs_sub_le u a z,he.trans (min_le_right _ _),abs_sub_comm u a]
    have hu : d^2/4 ≤ (a-z)^2 := by nlinarith [sq_abs (a-z)]
    have hu' : (z:ℝ)^2/2 - (|u|+1)^2 ≤ (a-z)^2 := by
      nlinarith [sq_abs a,abs_nonneg a,sq_nonneg ((z:ℝ)-2*a)]
    rw [tooth,tooth,←exp_add,←exp_add,exp_le_exp,rate]
    have hp' := pi_pos
    have h0 : d^2/4*k + ((z:ℝ)^2/2-(|u|+1)^2) ≤ 2*k*(a-z)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ k by linarith),
        mul_le_mul_of_nonneg_right hk (sq_nonneg (a-z))]
    linarith [mul_le_mul_of_nonneg_left h0 hp'.le,
      mul_le_mul_of_nonneg_right hα (sq_nonneg (a-z))]
  apply (P.upper _).trans
  rw [lump,←mul_assoc,comb,comb,←tsum_mul_left]
  exact (tooth_sum (div_pos pi_pos P.alpha_pos) a).tsum_le_tsum h
    ((tooth_sum (by positivity : 0 < π/12) 0).mul_left _)

#print axioms gap
end
end E68.Sieve
