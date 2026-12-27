import QuadGap
import Mathlib.Analysis.Complex.ExponentialBounds
namespace E68.Quad
open E68.Differences Real
noncomputable section
set_option maxHeartbeats 900000

def rho (n : ℕ) : ℝ := 2/((n:ℝ)+2)

theorem geo_F {n h : ℕ} (hn : 1 ≤ n) (hh : 4*h ≤ n*n) (t : ℕ) :
    F (n+t) h ≤ F n h * rho n ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hs := F_bound (by omega : 1 ≤ n+t)
      (hh.trans (Nat.mul_le_mul (by omega) (by omega)))
    have hp := (F_bound (by omega : 1 ≤ n+t+1)
      (hh.trans (Nat.mul_le_mul (by omega) (by omega)))).1
    rw [show n+(t+1)=n+t+1 by omega,pow_succ,← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (show 0 ≤ rho n by unfold rho; positivity))
    unfold rho
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    have ht : (n:ℝ) ≤ ↑(n+t:ℕ) := by exact_mod_cast (show n ≤ n+t by omega)
    nlinarith only [hs.2, mul_le_mul_of_nonneg_right ht hp.le]

theorem geo_sq {n : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    f (n+t)^2 ≤ f n ^ 2 * rho n ^ t := by
  have h1 : 0 < rho n := by unfold rho; positivity
  have h2 : rho n ≤ 1 := by
    unfold rho
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have he : f (n+t) ≤ f n * rho n ^ t := geo_F hn (h:=0) (by omega) t
  refine (pow_le_pow_left₀ (by unfold f; positivity) he 2).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact pow_le_of_le_one (by positivity) (pow_le_one₀ h1.le h2) (by decide)

theorem J_raw {i h : ℕ} (hi : 1 ≤ i) (hh : 4*h ≤ (i+1)*(i+1)) :
    (↑(i+1:ℕ):ℝ) * Δ h J i ≤
      (↑(i+1:ℕ)+2:ℝ) * (F (i+1) h + 2*f (i+1)^2) := by
  let n := i+1
  have hn : 1 ≤ n := by omega
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < rho n := by unfold rho; positivity
  have hu : rho n < 1 := by
    unfold rho
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have ht := (hasSum_geometric_of_lt_one hp.le hu).mul_left (F n h + 2*f n^2)
  have hs := J_sum hi h
  rw [← hs.tsum_eq]
  have hl : ∑' t : ℕ, Δ h (part (t+1)) i ≤ (F n h + 2*f n^2)*(1-rho n)⁻¹ := by
    rw [← ht.tsum_eq]
    apply hs.summable.tsum_le_tsum _ ht.summable
    intro t
    refine (part_bounds hi (Nat.succ_pos t) hh).2.2.trans ?_
    rw [show i+(t+1)=n+t by omega, add_mul, mul_assoc]
    exact add_le_add (geo_F hn hh t) (mul_le_mul_of_nonneg_left (geo_sq hn t) (by norm_num))
  refine (mul_le_mul_of_nonneg_left hl hn'.le).trans_eq ?_
  change (n:ℝ)*_ = ((n:ℝ)+2) * (F n h + 2*f n^2)
  rw [show (1-rho n)⁻¹ = ((n:ℝ)+2)/n by
    unfold rho
    rw [show (1:ℝ) - 2/((n:ℝ)+2) = (n:ℝ)/(n+2) by field_simp; ring]
    exact inv_div _ _]
  field_simp

theorem F_exp {n h : ℕ} (hn : 1 ≤ n) (hh : 4*h ≤ n*n) :
    exp (-(n:ℝ)/2) * f n ≤ F n h := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (show 0 ≤ f n by unfold f; positivity))
    (F_lower hn hh)
  have hx : exp (-(2:ℝ)/n) ≤ (n:ℝ)/(n+2) := by
    rw [neg_div,exp_neg, inv_le_iff_one_le_mul₀ (by positivity)]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2/n)) hn'.le
    rw [add_mul,div_mul_cancel₀ _ hn'.ne'] at ht
    linarith
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hx h)
  rw [← Real.exp_nat_mul,exp_le_exp]
  have hh' : 4*(h:ℝ) ≤ (n:ℝ)*n := by exact_mod_cast hh
  field_simp
  linarith

theorem fact_big {n : ℕ} (hn : 10 ≤ n) : 4*n*2^n ≤ n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ,pow_succ]
    have hx : 4*(n+1)*2^n*2 ≤ 4*n*2^n*(n+1) := by
      have ha : 4*(n+1)*2 ≤ 4*n*(n+1) := by nlinarith
      nlinarith only [Nat.mul_le_mul_right (2^n) ha]
    nlinarith only [hx, Nat.mul_le_mul_left (n+1) ih]

theorem F_sq {n h : ℕ} (hn : 10 ≤ n) (hh : 4*h ≤ n*n) :
    4*(n:ℝ)*f n^2 ≤ F n h := by
  have he : exp (1/2) ≤ 2 := by
    have ht : exp (1/2)*exp (1/2) < 3 := by
      rw [←exp_add,show (1:ℝ)/2+1/2=1 by norm_num]
      exact exp_one_lt_three
    nlinarith
  have hg : 4*(n:ℝ)*exp ((n:ℝ)/2) ≤ (n.factorial:ℝ) := by
    rw [show (n:ℝ)/2 = n*(1/2:ℝ) by ring, exp_nat_mul]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he n)
      (by positivity)).trans (by exact_mod_cast fact_big hn)
  refine le_trans ?_ (F_exp (by omega : 1 ≤ n) hh)
  unfold f
  rw [neg_div,exp_neg]
  field_simp
  linarith

theorem J_upper {i h : ℕ} (hi : 10 ≤ i+1) (hh : 4*h ≤ (i+1)*(i+1)) :
    ((i:ℝ)+1)*Δ h J i ≤ ((i:ℝ)+4)*F (i+1) h := by
  have hs := F_sq hi hh
  have hu := J_raw (by omega : 1 ≤ i) hh
  push_cast at hs hu
  have hi' : (9:ℝ) ≤ i := by exact_mod_cast (show 9 ≤ i by omega)
  nlinarith only [hs,hu,mul_le_mul_of_nonneg_right hi' (sq_nonneg (f (i+1))),
      sq_nonneg (f (i+1))]

end
#print axioms J_raw
#print axioms F_exp
#print axioms J_upper
end E68.Quad
