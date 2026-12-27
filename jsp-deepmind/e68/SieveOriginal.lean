import SieveGap
import SieveLayers
namespace E68.Sieve
open Finset Real E68.Phase
noncomputable section
set_option maxHeartbeats 1700000
variable {m K : ℕ}

def diag (q : ℤ) (K : ℕ) : Point (Fin K) := fun _ => -q

theorem diagonal {q p : ℤ} (hm : 3 ≤ m) (hs : (q:ℝ)*Hyper.S=p) (K : ℕ) :
    (spec hm K).energy (q*(H m:ℝ)-p) (diag q K) ≤
      (q:ℝ)^2*((6*K+4)/base m^2) := by
  have hA := Apos hm
  have he : q*(H m:ℝ)-p - (spec hm K).drift (diag q K) = -(q:ℝ)*y m K := by
    rw [split_x (by omega : 2 ≤ m) K] at hs
    simp only [Params.drift,diag,spec,Int.cast_neg,←sum_mul,sum_range_eq]
    linear_combination hs
  have h1 : (-(q:ℝ)*y m K)^2/(spec hm K).s ≤ q^2*(4/base m^2) := by
    have hw := (y_tape (show 2 ≤ m by omega)).pos K
    rw [mul_pow,neg_sq]
    apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hw.le (small_tail hm K) 2) (sq_nonneg _)) ((spec hm K).sp.le))
    simp only [spec]
    apply le_of_eq
    rw [pow_succ]
    field_simp
    ring
  have h2 : norm (spec hm K).h (diag q K) ≤ (q:ℝ)^2*(6*K/base m^2) := by
    simp only [norm,diag,Int.cast_neg,neg_sq,←sum_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (weights hm K) (sq_nonneg _)
  rw [Params.energy,he]
  exact (add_le_add h1 h2).trans_eq (by ring)

def test (hm : 3 ≤ m) (K : ℕ) (q : ℤ) := (spec hm K).detect (q*(H m:ℝ))

theorem hit {q p : ℤ} (hm : 3 ≤ m)
    (hs : (q:ℝ)*(∑' i : ℕ,1 / (((i+2).factorial:ℝ)-1))=p) (K : ℕ) :
    exp (-π*(q:ℝ)^2*((6*K+4)/base m^2)) ≤ test hm K q := by
  apply le_trans _ ((spec hm K).ad_one (q*(H m:ℝ)) p (diag q K)).1
  rw [mul_assoc,exp_le_exp]
  exact mul_le_mul_of_nonpos_left (diagonal hm hs K) (neg_nonpos.mpr pi_pos.le)

theorem margin (hm : 3 ≤ m) (q : ℤ) :
    |q*(H m:ℝ)-q*Hyper.S| ≤ |(q:ℝ)| *(2/base m) := by
  have h := split_x (show 2 ≤ m by omega) 0
  simp only [range_zero,sum_empty,add_zero] at h
  have hv := small_tail hm 0
  have hp := (y_tape (by omega : 2 ≤ m)).pos 0
  rw [←mul_sub,h,show (H m:ℝ)-((H m:ℝ)+y m 0) = -y m 0 by ring,abs_mul,abs_neg,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left (by simpa using hv) (abs_nonneg _)

theorem miss {q : ℤ} (hm : 3 ≤ m) (hk : 0 < K)
    {d : ℝ} (hd : 0 < d)
    (hs : ∀ z : ℤ, d ≤ |(q:ℝ)*(∑' i : ℕ,1 / (((i+2).factorial:ℝ)-1))-z|)
    (h : |(q:ℝ)| *(2/base m) ≤ min 1 (d/2)) :
    test hm K q ≤ exp (-rate d * K) * lump |q*Hyper.S| :=
  gap _ (by exact_mod_cast hk) (sharp hm hk) hd ((margin hm q).trans h) hs

#print axioms hit
#print axioms miss
end
end E68.Sieve
