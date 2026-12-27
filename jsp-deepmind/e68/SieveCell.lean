import PhaseOriginal
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace E68.Sieve
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {ι : Type}

abbrev Point (ι : Type) := ι → ℤ

def strip (u : Point ι) : ι → Fin 2 := fun i => ⟨((u i)%2).toNat,by omega⟩
def rep (v : ι → Fin 2) : Point ι := fun i => (v i).val

theorem strip_rep (u : Point ι) (i : ι) : rep (strip u) i = u i % 2 := by
  simp [rep,strip]; omega

def turn (p : Point ι × Point ι) : Point ι × Point ι := (p.1+p.2,p.1-p.2)
def back (p : Point ι × Point ι) : Point ι × Point ι :=
  (fun i => (p.1 i + p.2 i)/2, fun i => (p.1 i - p.2 i)/2)

theorem back_turn (p : Point ι × Point ι) : back (turn p) = p := by
  ext i <;> simp only [back,turn,Pi.add_apply,Pi.sub_apply] <;> omega

theorem turn_ok (p : Point ι × Point ι) :
    strip (turn p).1 = strip (turn p).2 := by
  funext i
  apply Fin.ext
  simp only [turn,strip,Pi.add_apply,Pi.sub_apply]
  omega

theorem turn_back {p : Point ι × Point ι} (h : strip p.1 = strip p.2) : turn (back p) = p := by
  ext i <;> have h1 := congrArg (fun t => rep t i) h <;>
    simp only [strip_rep,turn,back,Pi.add_apply,Pi.sub_apply] at * <;> omega

theorem inj : Function.Injective (@turn ι) := Function.LeftInverse.injective back_turn

variable [Fintype ι] [DecidableEq ι]
def matched (s : Finset (Point ι)) := (s ×ˢ s).filter fun u => strip u.1 = strip u.2

theorem sum_square (s : Finset (Point ι)) (g h : Point ι → ℝ) :
    ∑ p ∈ matched s, g p.1 * h p.2 =
      ∑ z : ι → Fin 2, (∑ a ∈ s with strip a=z,g a) * (∑ b ∈ s with strip b=z,h b) := by
  simp only [matched,sum_filter,sum_product]
  simp_rw [←sum_filter]
  rw [←sum_fiberwise s strip (fun a => ∑ b ∈ s with strip a=strip b, g a * h b)]
  apply sum_congr rfl
  intro z _
  rw [sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [(mem_filter.mp ha).2,mul_sum]
  congr 1
  ext b
  simp [eq_comm]

#print axioms inj
#print axioms sum_square
end
end E68.Sieve
