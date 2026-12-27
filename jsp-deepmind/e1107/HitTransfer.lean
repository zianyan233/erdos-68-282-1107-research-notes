import HitMoment
import ConicLift

/-! 射线平均的幂矩，从模型和误差回推真实漏点的总权重。 -/
namespace Erdos1107.Hit
open Finset
noncomputable section
variable {ι Ω : Type*} [DecidableEq ι] [Fintype ι] [Fintype Ω] {k : ℕ}

def mixed (w : Ω → ℝ) (Z : Ω → ι → ℝ) (t : Fin k → ι) :=
  ∑ x,w x*∏ j,Z x (t j)

omit [DecidableEq ι] in
lemma expand (w : Ω → ℝ) (Z : Ω → ι → ℝ) (k : ℕ) :
    ∑ x,w x*(∑ i,Z x i)^k = ∑ t : Fin k → ι, mixed w Z t := by
  simp only [mixed,Fintype.sum_pow,mul_sum]
  rw [sum_comm]

variable {p : ι → ℝ} {E : Finset (ι×ι)} {u v d : ℝ} {A : (Fin k → ι) → ℝ}

theorem transfer (h : Data ι k p E u v d A) (hp : ∑ i,p i≤1)
    (hk : Even k) {w : Ω → ℝ} (hw : ∀ x,0≤w x) (Z : Ω → ι → ℝ)
    (τ : ℝ) (ha : (∑ t : Fin k → ι, mixed w Z t) ≤ (∑ t,A t)+τ)
    (S : Finset Ω) (a : ℝ) (hS : ∀ x ∈ S, a≤∑ i,Z x i) (hn : 0≤a) :
    (∑ x ∈ S,w x)*a^k ≤ budget k p E u v d+τ := by
  calc
    _ ≤ ∑ x ∈ S,w x*(∑ i,Z x i)^k := by
      rw [sum_mul]
      exact sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hn (hS x hx) _) (hw x))
    _ ≤ ∑ x,w x*(∑ i,Z x i)^k := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun x _ _ => mul_nonneg (hw x) (hk.pow_nonneg _))
    _ ≤ _ := by rw [expand];exact ha.trans (add_le_add_left (h.upper hp) _)

theorem misses (h : Data ι k p E u v d A) (hp : ∑ i,p i=1)
    (hk : Even k) {w : Ω → ℝ} (hw : ∀ x,0≤w x) (R : Ω → ι → ℝ)
    (τ : ℝ) (ha : (∑ t : Fin k → ι, mixed w (fun x i => p i-R x i) t) ≤ (∑ t,A t)+τ)
    (m b : ℕ) (P H : Ω → ℕ) (hP : ∀ x,P x ∣ H x) (hH : ∀ x,0<H x)
    (hr : ∀ x i, 0<R x i → Conic.Shape b (m*(P x)^3))
    (S : Finset Ω) (hS : ∀ x ∈ S, ¬ SumOfRPowerful 3 (m*(H x)^3)) :
    ∑ x ∈ S,w x ≤ budget k p E u v d+τ := by
  have hl : ∀ x ∈ S, 1≤∑ i,(p i-R x i) := by
    intro x hx
    rw [←hp]
    refine sum_le_sum (fun i _ => ?_)
    have h' : R x i≤0 := le_of_not_gt (fun he =>
      hS x hx (Conic.original (Conic.scale (hr x i he) (hP x) (hH x))))
    linarith
  simpa only [one_pow,mul_one] using
    transfer h hp.le hk hw _ τ ha S 1 hl zero_le_one

#print axioms expand
#print axioms transfer
#print axioms misses
end
end Erdos1107.Hit
