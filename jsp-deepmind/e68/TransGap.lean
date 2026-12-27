import TransCost

namespace E68.Transfer
open E68.Quad E68.Differences
set_option maxHeartbeats 1250000

def A (n h k : ℕ) := k*P n h + P n (h+1)
def B (n h k : ℕ) := k*Q n h + Q n (h+1)

theorem error_bound {n h a b L : ℕ} (hn : 2 ≤ n) (hh : 4 ≤ h) (hle : h ≤ n)
    (hb : 4^h * a ≤ L * n.factorial)
    (h1 : 0 < (b:ℝ) - a * r 1 n)
    (h2 : (b:ℝ) - a * r 1 n ≤ L * Δ h (r 1) n) :
    0 < (b:ℝ) - a * c n ∧ 4^h * ((b:ℝ)-a * c n) ≤ L * (2*(h:ℝ)+1) := by
  have hj := J_bounds hn
  have he : (b:ℝ) - a * c n = (b:ℝ) - a * r 1 n + a * J n := by unfold J;ring
  rw [he]
  refine ⟨add_pos_of_pos_of_nonneg h1 (mul_nonneg (by positivity) hj.1.le),?_⟩
  rw [mul_add]
  have hb' : (4:ℝ)^h * a ≤ L * (n.factorial:ℝ) := by exact_mod_cast hb
  have hx := mul_le_mul_of_nonneg_right hb' hj.1.le
  rw [mul_assoc,mul_assoc] at hx
  have hy := mul_le_mul_of_nonneg_left hj.2 (show 0 ≤ (L:ℝ) by positivity)
  have hw := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (4:ℝ)^h by positivity)
  rw [mul_left_comm ((4:ℝ)^h) (L:ℝ)] at hw
  have hz := mul_le_mul_of_nonneg_left (δ_hi hh hle) (show 0 ≤ (L:ℝ) by positivity)
  linarith only [hx,hy,hw,hz]

theorem single {n h : ℕ} (hh : 4 ≤ h) (ho : Odd h) (hc : budget n h) :
    0 < (Q n h:ℝ) - P n h * c n ∧
    4^h * ((Q n h:ℝ)-P n h * c n) ≤ 2*(h:ℝ)+1 := by
  have h1 := hc.1
  have he : (Q n h:ℝ) - P n h * r 1 n = Δ h (r 1) n := by
    have h := pair_spec n h
    rw [ho.neg_one_pow] at h
    linarith
  have hb := save hc (by omega : h ≤ h+1)
  have hh' := error_bound (a := P n h) (b := Q n h) (L := 1) (by omega : 2 ≤ n)
    hh (by omega) (by simpa using hb) (by rw [he];exact r_posdif (by decide) _ _)
      (by rw [he];simp)
  simpa using hh'

theorem mixed {n h k : ℕ} (hh : 4 ≤ h) (ho : Odd h) (hc : budget n h) (hk : 1 ≤ k) :
    0 < (B n h k:ℝ) - A n h k * c n ∧
    4^h * ((B n h k:ℝ)-A n h k * c n) ≤ ((k:ℝ)+1)*(2*(h:ℝ)+1) := by
  have h1 := hc.1
  have he : (B n h k:ℝ) - A n h k * r 1 n =
      k * Δ h (r 1) n - Δ (h+1) (r 1) n := by
    have hu := pair_spec n h
    have hv := pair_spec n (h+1)
    rw [pow_succ,ho.neg_one_pow] at hv
    rw [ho.neg_one_pow] at hu
    rw [A,B];push_cast
    linear_combination -(k:ℝ)*hu - hv
  have hb : 4^h*A n h k ≤ (k+1)*n.factorial := by
    rw [A,mul_add,mul_left_comm,add_mul,one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left k (save hc (by omega))) (save hc le_rfl)
  have hd : 0 < Δ h (r 1) n := r_posdif (by decide) _ _
  have hj : 0 < Δ h (r 1) (n+1) := r_posdif (by decide) _ _
  have hz : 0 < Δ (h+1) (r 1) n := r_posdif (by decide) _ _
  rw [← Nat.cast_add_one]
  apply error_bound (by omega) hh (by omega) hb
  · rw [he,Δsucc]
    have hm : (1:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith only [hj,le_mul_of_one_le_left hd.le hm]
  · rw [he,Nat.cast_add_one];linarith

#print axioms single
#print axioms mixed
end E68.Transfer
