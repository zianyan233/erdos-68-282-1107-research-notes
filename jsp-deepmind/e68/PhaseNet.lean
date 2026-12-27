import PhaseTape
import Mathlib.Algebra.Order.Round

namespace E68.Phase
open Finset
noncomputable section
set_option maxHeartbeats 1200000

def radius (f : ℕ → ℝ) (L : ℕ) (k : ℕ) := ((L:ℝ) + ∑ j ∈ range k, 1 / f j) / 2

theorem radius_step (f : ℕ → ℝ) (L k : ℕ) :
    radius f L (k+1) = radius f L k + (1/2)/f k := by
  rw [radius,radius,sum_range_succ]
  ring

theorem grid_point {L : ℕ} (hL : 0 < L) (b : ℤ) (T : ℝ) :
    ∃ n : ℤ, |(↑(b+(L:ℤ)*n:ℤ):ℝ)-T| ≤ L / 2 := by
  have hp : (0:ℝ) < L := by positivity
  refine ⟨round ((T-b)/L),?_⟩
  push_cast
  rw [abs_sub_comm]
  have h := abs_sub_round ((T-b)/L)
  have he : T - ((b:ℝ)+L*(round ((T-b)/L):ℝ)) =
      (L:ℝ)*((T-b)/L-(round ((T-b)/L):ℝ)) := by field_simp;ring
  rw [he,abs_mul,abs_of_pos hp]
  linarith only [mul_le_mul_of_nonneg_left h hp.le]

theorem cover {f : ℕ → ℝ} (hf : ∀ j, 0 < f j) (θ : ℕ → ℝ)
    {L : ℕ} (hL : 0 < L) (b : ℤ) (K : ℕ) (T : ℝ) :
    ∃ n : ℤ, let t : ℝ := ↑(b+(L:ℤ)*n:ℤ)
             |t-T| ≤ radius f L K ∧
             ∀ i < K, ∃ u : ℤ, |t*f i-θ i-u| ≤ f i * radius f L i := by
  induction K generalizing T with
  | zero =>
    obtain ⟨n,hn⟩ := grid_point hL b T
    exact ⟨n,by simpa [radius] using hn,fun i hi => by omega⟩
  | succ K ih =>
    let w := round (T*f K-θ K)
    let U := (θ K+w)/f K
    have hp := hf K
    have hu : U*f K = θ K+w := div_mul_cancel₀ _ hp.ne'
    have hv : |U-T| ≤ (1/2)/f K := by
      rw [le_div_iff₀ hp,←abs_of_pos hp,←abs_mul,sub_mul,hu,abs_sub_comm,
        show T*f K-(θ K+w) = T*f K-θ K-w by ring]
      exact abs_sub_round _
    obtain ⟨n,hn,hh⟩ := ih U
    let t : ℝ := ↑(b+(L:ℤ)*n:ℤ)
    refine ⟨n,?_,?_⟩
    · rw [radius_step]
      exact (abs_sub_le t U T).trans (add_le_add hn hv)
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
    · exact hh i h
    subst i
    refine ⟨w,?_⟩
    change |t*f K-θ K-w| ≤ _
    rw [show t*f K-θ K-w = f K*(t-U) by rw [mul_sub,mul_comm _ U,hu]; ring,
      abs_mul,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left hn hp.le

theorem radius_cost {f : ℕ → ℝ} {A C : ℝ} (hf : Tape f A C) (k : ℕ) :
    2 * (A-1) * radius f 1 k ≤ A^(k+1)-1 := by
  have ha := hf.large
  have ha' : 0 < A := by linarith
  induction k with
  | zero => simp [radius];linarith
  | succ k ih =>
    rw [radius_step,pow_succ A (k+1)]
    have hp := one_div_le_one_div_of_le (by positivity : 0 < 1/A^(k+1)) (hf.low k)
    rw [one_div_one_div] at hp
    have hm := mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ A-1)
    rw [show (1:ℝ)/2/f k = (1/f k)/2 by ring]
    linarith only [ih,hm]

end
#print axioms cover
#print axioms radius_cost
end E68.Phase
