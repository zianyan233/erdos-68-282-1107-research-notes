import RoundCong

namespace E68.Squares
open E68.Hyper
noncomputable section
set_option maxHeartbeats 1300000

theorem fac_bound {n : ℕ} (hn : 16 ≤ n) : 8*(n+2)^4 ≤ n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ]
    refine le_trans ?_ (Nat.mul_le_mul_left _ ih)
    calc
      _ ≤ 8*(2*(n+2))^4 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 4)
      _ = 16*(8*(n+2)^4) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem Cbig {n : ℕ} (hn : 16 ≤ n) : 4*((n:ℝ)+2)^2 ≤ C n := by
  have ha : 8*((n:ℝ)+2)^4 ≤ n.factorial := by exact_mod_cast fac_bound hn
  have hb : (4*((n:ℝ)+2)^2)^2 ≤ C n^2 := by rw [Csq];linarith
  exact le_of_sq_le_sq hb (Cpos n).le

theorem small_cap {n : ℕ} (hn : 16 ≤ n) : cap n + 3 < C n := by
  have h0 : (16:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have h1 : (10:ℝ)/n ≤ 1 := by rw [div_le_iff₀ hp];linarith
  have h2 : 6 < C n := by nlinarith [Cbig hn]
  unfold cap
  linarith [mul_le_mul_of_nonneg_left h1 (Cpos n).le]

theorem small_scale {n : ℕ} (hn : 16 ≤ n) :
    ((n:ℝ)+2)*C n < (n.factorial:ℝ)/((n:ℝ)+2) := by
  have hp := Cpos n
  rw [lt_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left (Cbig hn) hp.le,Csq n,show 0 < (n.factorial:ℝ) by positivity]

theorem small_index {n : ℕ} (hn : 16 ≤ n) : C n < n.factorial/((n:ℝ)+2) := by
  apply lt_of_le_of_lt _ (small_scale hn)
  exact le_mul_of_one_le_left (Cpos _).le (by linarith [Nat.cast_nonneg (α:=ℝ) n])

theorem exact_phase {n : ℕ} (hn : 16 ≤ n) {z : ℤ} (hz : n.factorial*S = z) :
    (g n:ℝ) = E n + θ n := by
  have ha := residue_id (by omega : 2 ≤ n)
  have hb := frac_bound (by omega : 4 ≤ n)
  have hc := g_range n
  have hs : cap n + 3 < (n.factorial:ℝ) := by
    apply (small_cap hn).trans
    apply (small_index hn).trans_le
    exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  rw [hz] at ha
  rcases lt_trichotomy z (lift n) with h|h|h
  · have hh : (1:ℝ) ≤ (lift n:ℝ)-z := by exact_mod_cast (show (1:ℤ) ≤ lift n-z by omega)
    linarith [mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ n.factorial by positivity)]
  · rw [h,sub_self,mul_zero,sub_zero] at ha; exact ha
  · have hh : (1:ℝ) ≤ (z:ℝ)-lift n := by exact_mod_cast (show (1:ℤ) ≤ z-lift n by omega)
    linarith [mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ n.factorial by positivity)]

#print axioms Cbig
#print axioms small_scale
#print axioms exact_phase
end
end E68.Squares
