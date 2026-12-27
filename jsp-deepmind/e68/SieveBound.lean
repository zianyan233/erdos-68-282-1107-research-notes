import SieveMatch
import SieveComb
namespace E68.Sieve.Params
open Real
noncomputable section
set_option maxHeartbeats 1400000
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Params ι)

omit [DecidableEq ι] in
theorem stack_even (a : ℝ) : P.stack (-a)=P.stack a := by
  rw [stack,stack,←(Equiv.neg ℤ).tsum_eq (P.teeth (-a))]
  apply tsum_congr
  intro z
  change P.mass (-a-↑(-z:ℤ)) = P.mass (a-z)
  rw [Int.cast_neg,show -a - -(z:ℝ) = -(a-z) by ring,P.even]

theorem level (a : ℝ) (y : Point ι) : P.load a y ≤ P.detect a := by
  rw [detect,le_div_iff₀ (P.stack_pos _)]
  have hv : P.stack 0 * (2*P.load a y) ≤ P.stack a + P.stack (-a) := by
    rw [stack,stack,stack,←tsum_mul_right,←(P.teeth_sum a).tsum_add (P.teeth_sum (-a))]
    refine ((P.teeth_sum 0).mul_right _).tsum_le_tsum ?_ ((P.teeth_sum a).add (P.teeth_sum (-a)))
    intro z
    simpa only [teeth,zero_sub,neg_add_eq_sub,show -(z:ℝ)-a=-a-z by ring] using
      P.sandwich (0-z) a y
  rw [P.stack_even] at hv
  linarith

omit [DecidableEq ι] in
theorem periodic (a : ℝ) (z : ℤ) : P.detect (a-z) = P.detect a := by
  have he : P.stack (a-z) = P.stack a := by
    rw [stack,stack,←(Equiv.addLeft z).tsum_eq (P.teeth a)]
    apply tsum_congr
    intro n
    change P.mass (a-z-n) = P.mass (a-↑(z+n:ℤ))
    rw [Int.cast_add,sub_add_eq_sub_sub]
  rw [detect,he,detect]

theorem ad_one (a : ℝ) (z : ℤ) (y : Point ι) :
    exp (-π*((a-z-P.drift y)^2/P.s+norm P.h y)) ≤ P.detect a ∧
    P.detect a ≤ comb (π/P.alpha) a := by
  refine ⟨?_,P.upper _⟩
  rw [←P.periodic a z]
  exact P.level _ _

#print axioms stack_even
#print axioms ad_one
end
end E68.Sieve.Params
