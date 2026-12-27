import SieveStretch
import SieveParity
import SievePlane
namespace E68.Sieve.Params
open Real
noncomputable section
set_option maxHeartbeats 1600000
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Params ι)

def load (a : ℝ) (x : Point ι) := exp (-π*P.energy a x)
def mass (a : ℝ) := ∑' x, P.load a x

omit [DecidableEq ι] in
theorem load_pos (a : ℝ) (x : Point ι) : 0 < P.load a x := exp_pos _

theorem load_sum (a : ℝ) : Summable (P.load a) := by
  refine Summable.of_nonneg_of_le (fun _ => (P.load_pos _ _).le) ?_ (summable_norm P.hp pi_pos)
  exact fun x => exp_le_exp.mpr (mul_le_mul_of_nonpos_left (P.norm_le a x) (neg_nonpos.mpr pi_pos.le))

theorem mass_pos (a : ℝ) : 0 < P.mass a :=
  (P.load_pos a 0).trans_le ((P.load_sum _).le_tsum 0 (fun _ _ => (P.load_pos _ _).le))

theorem raw (a : ℝ) : P.mass a ^ 4 ≤ P.mass (2*a) * P.mass 0 ^ 3 := by
  apply quadruple (f:=P.load) (g:=fun b x => exp (-π/2*P.energy b x))
    (fun _ _ => (exp_pos _).le) (fun _ _ => (exp_pos _).le) P.load_sum
  intro u v x y
  rw [load,load,←exp_add,←exp_add]
  exact congrArg exp (by linear_combination π/2 * P.plane u v x y)

omit [DecidableEq ι] in
theorem slope {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (a : ℝ) (x : Point ι) :
    P.load a x ≤ exp (-(1-ε)*(π/P.alpha)*a^2)*exp (-(ε*π)*norm P.h x) := by
  rw [load,←exp_add,exp_le_exp]
  have ht : (1-ε)*(a^2/P.alpha)+ε*norm P.h x ≤ P.energy a x := by
    linarith [mul_le_mul_of_nonneg_left (P.schur a x) (sub_nonneg.mpr h1),
      mul_le_mul_of_nonneg_left (P.norm_le a x) h0.le]
  linear_combination π * ht

theorem wall (a : ℝ) : P.mass a ≤ exp (-(π/P.alpha)*a^2)*P.mass 0 := by
  apply upgrade P.mass_pos P.raw (div_pos pi_pos P.alpha_pos)
  intro ε h0 h1
  have hs := summable_norm P.hp (mul_pos h0 pi_pos)
  refine ⟨_, (exp_pos _).trans_le (hs.le_tsum 0 (fun _ _ => (exp_pos _).le)),?_⟩
  intro x
  rw [mass,←tsum_mul_left]
  exact (P.load_sum x).tsum_le_tsum (P.slope h0 h1 x) (hs.mul_left _)

#print axioms mass_pos
#print axioms raw
#print axioms wall
end
end E68.Sieve.Params
