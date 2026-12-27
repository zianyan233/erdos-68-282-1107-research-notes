import MirrorBase

namespace E68.Frame
open Finset
set_option maxHeartbeats 1250000

def W (r m : ℕ) : ℕ → ℤ
  | 0 => 1
  | s+1 => ((m:ℤ)-r-s-1)*W r m s

theorem wstep (r m s : ℕ) : W r m (s+1) = ((m:ℤ)-r-s-1)*W r m s := rfl

theorem sh (r m s : ℕ) : W r (m+1) (s+1) = ((m:ℤ)-r)*W r m s := by
  induction s with
  | zero => simp [W];ring
  | succ s ih =>
    rw [wstep,ih,wstep r m]
    push_cast;ring

theorem diff (r m s : ℕ) :
    W r (m+1) (s+1) = W r m (s+1) + ((s:ℤ)+1)*W r m s := by
  rw [sh,wstep];ring

theorem low {r m : ℕ} (hm : m ≤ r) (s : ℕ) :
    W r m s = (-1:ℤ)^s * ((r-m+1).ascFactorial s:ℤ) := by
  induction s with
  | zero => simp [W]
  | succ s ih =>
    rw [wstep,ih,pow_succ,Nat.ascFactorial_succ]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hm,Nat.cast_one]
    ring

theorem low_dvd {r m s t : ℕ} (hm : m ≤ r) (ht : t ≤ s) :
    (t.factorial:ℤ) ∣ W r m s := by
  rw [low hm,Nat.ascFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  apply dvd_mul_of_dvd_right
  apply dvd_mul_of_dvd_left
  exact_mod_cast Nat.factorial_dvd_factorial ht

theorem high (r j s : ℕ) : W r (r+1+j) s = (j.descFactorial s:ℤ) := by
  induction s with
  | zero => simp [W]
  | succ s ih =>
    rw [wstep,ih,Nat.descFactorial_succ]
    by_cases hj : s ≤ j
    · rw [Nat.cast_mul,Nat.cast_sub hj];push_cast;ring
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : j < s)]
      simp

theorem high_zero {j s : ℕ} (hj : j < s) (r : ℕ) : W r (r+1+j) s = 0 := by
  rw [high,Nat.descFactorial_eq_zero_iff_lt.mpr hj,Nat.cast_zero]

theorem high_pos {j s : ℕ} (hj : s ≤ j) (r : ℕ) : 0 < W r (r+1+j) s := by
  rw [high];exact_mod_cast Nat.pos_of_ne_zero (mt Nat.descFactorial_eq_zero_iff_lt.mp
    (not_lt_of_ge hj))

theorem high_mul (r j s : ℕ) :
    (j.factorial:ℤ)*W r (r+1+(s+j)) s = (↑(s+j).factorial:ℤ) := by
  rw [high]
  have h := Nat.factorial_mul_descFactorial (show s ≤ s+j by omega)
  rw [Nat.add_sub_cancel_left] at h
  exact_mod_cast h

theorem root (r s : ℕ) : W r (r+1) (s+1) = 0 := by
  simpa using high_zero (show 0 < s+1 by omega) r

#print axioms diff
#print axioms low_dvd
#print axioms high_mul
end E68.Frame
