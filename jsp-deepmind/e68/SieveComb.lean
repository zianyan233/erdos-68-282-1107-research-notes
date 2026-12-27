import SieveWall
namespace E68.Sieve
open Real
noncomputable section
set_option maxHeartbeats 1600000

def tooth (c a : ℝ) (z : ℤ) := exp (-c*(a-z)^2)
def comb (c a : ℝ) := ∑' z, tooth c a z

theorem tooth_sum {c : ℝ} (hc : 0 < c) (a : ℝ) :
    Summable (tooth c a) := by
  apply Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) _
    ((scalar (show 0 < c / 2 by linarith)).mul_left (exp (c*a^2)))
  intro z
  change exp (-c*(a-z)^2) ≤ exp (c*a^2)*exp (-(c/2)*(z:ℝ)^2)
  rw [←exp_add,exp_le_exp]
  nlinarith [mul_nonneg hc.le (sq_nonneg ((z:ℝ)-2*a))]

namespace Params
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Params ι)

def teeth (a : ℝ) := fun z : ℤ => P.mass (a-z)
def stack (a : ℝ) := ∑' z, P.teeth a z
def detect (a : ℝ) := P.stack a / P.stack 0

theorem teeth_sum (a : ℝ) : Summable (P.teeth a) := by
  exact Summable.of_nonneg_of_le (fun _ => (P.mass_pos _).le) (fun _ => P.wall _)
    ((tooth_sum (div_pos pi_pos P.alpha_pos) a).mul_right _)

theorem seed (a : ℝ) : P.mass a ≤ P.stack a := by
  simpa only [teeth,Int.cast_zero,sub_zero,stack] using
    (P.teeth_sum a).le_tsum 0 (fun _ _ => (P.mass_pos _).le)

theorem stack_pos (a : ℝ) : 0 < P.stack a :=
  (P.mass_pos a).trans_le (P.seed a)

theorem detect_pos (a : ℝ) : 0 < P.detect a :=
  div_pos (P.stack_pos a) (P.stack_pos _)

theorem upper (a : ℝ) : P.detect a ≤ comb (π/P.alpha) a := by
  rw [detect,div_le_iff₀ (P.stack_pos 0)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (P.seed 0) (tsum_nonneg (fun _ => (exp_pos _).le)))
  change _ ≤ (∑' z, tooth (π/P.alpha) a z)*P.mass 0
  rw [←tsum_mul_right]
  exact (P.teeth_sum a).tsum_le_tsum (fun _ => P.wall _)
    ((tooth_sum (div_pos pi_pos P.alpha_pos) a).mul_right _)

#print axioms upper
end Params
end
end E68.Sieve
