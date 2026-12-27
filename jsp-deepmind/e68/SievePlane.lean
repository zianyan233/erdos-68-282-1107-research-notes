import SieveNorm
namespace E68.Sieve
open Finset Real
noncomputable section
set_option maxHeartbeats 1500000

variable {ι : Type} [Fintype ι]

structure Params (ι : Type) where
  f : ι → ℝ
  h : ι → ℝ
  s : ℝ
  hp : ∀ i, 0 < h i
  sp : 0 < s

namespace Params
variable (P : Params ι)
def alpha := P.s + ∑ i, P.f i ^ 2 / P.h i

def drift (x : Point ι) : ℝ := ∑ i, P.f i * x i

def energy (a : ℝ) (x : Point ι) :=
  (a-P.drift x)^2/P.s + norm P.h x

theorem alpha_pos : 0 < P.alpha :=
  add_pos_of_pos_of_nonneg P.sp (sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (P.hp i).le))

theorem norm_le (a : ℝ) (x : Point ι) : norm P.h x ≤ P.energy a x :=
  le_add_of_nonneg_left (div_nonneg (sq_nonneg _) P.sp.le)

theorem complete (a b : ℝ) (x : Point ι) :
    2*b*a-b^2*P.alpha ≤ P.energy a x := by
  have h0 : 2*b*(a-P.drift x) - b^2*P.s ≤ (a-P.drift x)^2/P.s := by
    rw [le_div_iff₀ P.sp]
    nlinarith [sq_nonneg (a-P.drift x-b*P.s)]
  have h1 : 2*b*P.drift x-b^2*(∑ i, P.f i^2/P.h i) ≤ norm P.h x := by
    rw [drift,norm,mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_le_sum
    intro i _
    have he : b^2*(P.f i^2/P.h i) = (b*P.f i)^2/P.h i := by ring
    rw [he,sub_le_comm,le_div_iff₀ (P.hp i)]
    nlinarith [sq_nonneg (P.h i*(x i:ℝ)-b*P.f i)]
  rw [energy,alpha]
  linarith

theorem schur (a : ℝ) (x : Point ι) :
    a^2/P.alpha ≤ P.energy a x := by
  have h : 2*(a/P.alpha)*a - (a/P.alpha)^2*P.alpha = a^2/P.alpha := by
    have := P.alpha_pos
    field_simp;ring
  rw [←h]
  exact P.complete _ _ _

theorem drift_add (x y : Point ι) :
    P.drift (x+y)=P.drift x + P.drift y := by
  simp only [drift,Pi.add_apply,Int.cast_add,mul_add,sum_add_distrib]

theorem drift_sub (x y : Point ι) :
    P.drift (x-y)=P.drift x - P.drift y := by
  simp only [drift,Pi.sub_apply,Int.cast_sub,mul_sub,sum_sub_distrib]

theorem plane (a b : ℝ) (x y : Point ι) :
    P.energy (a+b) (x+y) + P.energy (a-b) (x-y) =
    2*(P.energy a x + P.energy b y) := by
  have hn : norm P.h (x+y)+norm P.h (x-y) = 2*(norm P.h x + norm P.h y) := by
    simp only [norm,Pi.add_apply,Int.cast_add,Pi.sub_apply,Int.cast_sub,
      ←sum_add_distrib,mul_sum]
    exact sum_congr rfl (fun i _ => by ring)
  simp only [energy,drift_add,drift_sub]
  linear_combination hn

#print axioms schur
#print axioms plane
end Params
end
end E68.Sieve
