import SlideEGF
import Mathlib.Analysis.Normed.Group.InfiniteSum
namespace E68.Slide
open Finset E68.Coupled
noncomputable section
set_option maxHeartbeats 1450000
variable {J L s K : ℕ}

def air (K s t : ℕ) : ℝ := (t:ℝ)^s*(2*K:ℝ)^t/t.factorial

theorem overhead (s : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (x+1)^s*(x+1-s) ≤ x^s*(x+1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.cast_succ,pow_succ,pow_succ]
    have hh : 0 ≤ (x+1)^s * (s:ℝ) := by positivity
    linarith only [mul_le_mul_of_nonneg_left ih hx,hh]

theorem air_le {t : ℕ} (hs : 2*s ≤ t) (hk : 8*K ≤ t) :
    air K s (t+1) ≤ air K s t * (1/2) := by
  have ht : (0:ℝ) ≤ t := by positivity
  have h1 : ((t:ℝ)+1)^s ≤ 2*(t:ℝ)^s := by
    apply le_of_mul_le_mul_right _ (show 0 < (t:ℝ)+1 by positivity)
    have hm : (2:ℝ)*s ≤ t := by exact_mod_cast hs
    linarith only [overhead s t ht,mul_nonneg
      (show 0 ≤ ((t:ℝ)+1)^s by positivity) (show 0 ≤ (t:ℝ)+1-2*s by linarith)]
  have h2 : 8*(K:ℝ) ≤ t := by exact_mod_cast hk
  have hf : (0:ℝ) < t.factorial := by exact_mod_cast Nat.factorial_pos _
  rw [air,air,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ (K:ℝ)*(2*K:ℝ)^t by positivity),
    mul_le_mul_of_nonneg_right (h2.trans (show (t:ℝ) ≤ t+1 by linarith))
      (show 0 ≤ (t:ℝ)^s*(2*K:ℝ)^t by positivity)]

theorem air_geom (hp : 0 < K) (hs : s ≤ J) (hj : 2*J ≤ L) (hl : 8*K ≤ L)
    (j : ℕ) : air K s (j+L) ≤ air K J L * (1/2)^j := by
  induction j with
  | zero =>
    rw [zero_add,pow_zero,mul_one,air,air]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ L by omega)) hs) (by positivity)
  | succ j ih =>
    rw [Nat.succ_add,pow_succ,←mul_assoc]
    exact (air_le (by omega) (by omega)).trans (mul_le_mul_of_nonneg_right ih (by norm_num))

theorem air_total (hp : 0 < K) (hs : s ≤ J) (hj : 2*J ≤ L) (hl : 8*K ≤ L)
    {A y : ℝ} (ha : 0 ≤ A) {f : ℕ → ℝ} (hf : HasSum f y)
    (hz : ∀ t < L, f t = 0) (hc : ∀ t, |f t| ≤ A * air K s t) :
    |y| ≤ A * air K J L * 2 := by
  rw [←hasSum_nat_add_iff' L, sum_eq_zero (fun i hi => hz i (mem_range.mp hi)),sub_zero] at hf
  have hg : HasSum (fun i : ℕ => (1/2:ℝ)^i) 2 := by
    have hh := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    rw [show (1-1/2:ℝ)⁻¹=2 by norm_num] at hh
    exact hh
  rw [←Real.norm_eq_abs]
  refine hf.norm_le_of_bounded (hg.mul_left (A*air K J L)) ?_
  intro i
  rw [Real.norm_eq_abs,mul_assoc]
  exact (hc _).trans (mul_le_mul_of_nonneg_left (air_geom hp hs hj hl i) ha)

#print axioms air_total
end
end E68.Slide
