import RoundBand

namespace E68.Squares
open E68.Stair
noncomputable section
set_option maxHeartbeats 1450000

theorem left_side {n k : ℕ} (hk : 2 ≤ k) (hx : (d k:ℝ) ≤ C n) :
    2*(d (k-1):ℝ) ≤ 3*C n/((k:ℝ)+1) := by
  have hv : (k:ℝ)*d (k-1) ≤ C n := by
    refine le_trans ?_ hx
    by_cases ht : 2 ≤ k-1
    · have hs := d_mul ht
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k),Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one,
        sub_add_cancel] at hs
      exact hs.le
    · have : k = 2 := by omega
      rw [this];norm_num [d,Nat.factorial]
  rw [le_div_iff₀ (by positivity)]
  have hl : (2:ℝ) ≤ k := by exact_mod_cast hk
  linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) (d (k-1)))]

theorem middle {n k : ℕ} (hk : 2 ≤ k) (hx : (d k:ℝ) ≤ C n) (hy : C n < d (k+1)) :
    (d k:ℝ) + 4*(n.factorial:ℝ)^2/(d (k+1):ℝ)^3 ≤ C n+C n/((k:ℝ)+1) := by
  have h0 := Cpos n
  have h1 := dr (by omega : 2 ≤ k+1)
  have hu : 4*(n.factorial:ℝ)^2/(d (k+1):ℝ)^3 ≤ C n^2/(d (k+1):ℝ) := by
    rw [show 4*(n.factorial:ℝ)^2 = C n^2*C n^2 by rw [Csq];ring]
    field_simp
    nlinarith
  have ht : (d k:ℝ) + C n^2/(d (k+1):ℝ) ≤ C n+C n*d k/(d (k+1):ℝ) := by
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy.le)]
  have hv : C n*d k/(d (k+1):ℝ) ≤ C n/((k:ℝ)+1) := by
    field_simp
    linarith [d_mul hk]
  linarith

theorem right_side {n k : ℕ} (hk : 2 ≤ k) (hy : C n < d (k+1)) :
    8*(n.factorial:ℝ)^2/(d (k+2):ℝ)^3 ≤ C n/((k:ℝ)+1) := by
  have h0 := Cpos n
  have h1 := dr (by omega : 2 ≤ k+2)
  have ha : ((k:ℝ)+1)*C n ≤ d (k+2) := by
    have he := d_mul (by omega : 2 ≤ k+1)
    rw [Nat.cast_succ] at he
    linarith [mul_le_mul_of_nonneg_left hy.le (by positivity : 0 ≤ (k:ℝ)+1),dr (by omega : 2 ≤ k+1)]
  rw [show 8*(n.factorial:ℝ)^2 = 2*C n*C n^3 by rw [mul_assoc,show C n*C n^3 = (C n^2)^2 by ring,Csq];ring]
  field_simp
  have hl : 2*((k:ℝ)+1) ≤ ((k:ℝ)+1)^3 := by
    have hh : (2:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [show 0 ≤ (k:ℝ)^3 by positivity]
  have hh := pow_le_pow_left₀ (by positivity) ha 3
  rw [mul_pow] at hh
  linarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ C n^3 by positivity)]

def cap (n : ℕ) := C n/4 * (1+10/(n:ℝ))

theorem upper {n : ℕ} (hn : 4 ≤ n) : E n ≤ cap n := by
  obtain ⟨k,hk,hkn,hx,hy,hz⟩ := cutoff hn
  have hh : C n/((k:ℝ)+1) ≤ 2*C n/n := by
    have hp : 0 < n := by omega
    have hs := Cpos n
    have hl : (n:ℝ) < 2*((k:ℝ)+1) := by exact_mod_cast hz
    field_simp
    linarith
  have h1 := left_side hk hx
  have h2 := middle hk hx hy
  have h3 := right_side hk hy
  have h4 := band hk hkn
  rw [mul_div_assoc] at h1 h2 h3 h4 hh
  rw [cap, mul_add,mul_one,show C n / 4 * (10 / (n:ℝ)) = 5/2*(C n/n) by ring]
  linarith

#print axioms middle
#print axioms upper
end
end E68.Squares
