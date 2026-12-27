import OrbitRat
import OrbitTail

namespace E68.Ripple
open Finset E68.Orbit E68.Differences E68.Quad E68.Stair
noncomputable section
set_option maxHeartbeats 1350000

def Near (a b r : ℝ) := ∃ z : ℤ, |a-b-z| ≤ r

theorem Near.weaken {a b r R : ℝ} (h : Near a b r) (hr : r ≤ R) :
    Near a b R := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z,hz.trans hr⟩

theorem Near.trans {a b c r t : ℝ} (h : Near a b r) (k : Near b c t) :
    Near a c (r+t) := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨w,hw⟩ := k
  refine ⟨z+w,?_⟩
  rw [Int.cast_add, show a-c-(z+w:ℝ)=(a-b-z)+(b-c-w) by ring]
  exact (abs_add_le _ _).trans (add_le_add hz hw)

theorem Near.sub {a b c d r t : ℝ} (h : Near a b r) (k : Near c d t) :
    Near (a-c) (b-d) (r+t) := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨w,hw⟩ := k
  refine ⟨z-w,?_⟩
  rw [Int.cast_sub, show a-c-(b-d)-(z-w:ℝ)=(a-b-z)-(c-d-w) by ring]
  exact (abs_sub _ _).trans (add_le_add hz hw)

def freq (n k : ℕ) := ψ (n+k)
variable {n i : ℕ}

theorem freq_pos (hn : 100 ≤ n) (k : ℕ) : 0 < freq n k :=
  div_pos (by linarith [cpos (by omega : 2 ≤ n+k)]) (dr (by omega))

theorem dscale (hi : 100 ≤ i) : 2*(i:ℝ) ≤ d i := by
  exact_mod_cast (le_trans (show 2*i ≤ i*(i+3) by nlinarith) (dlarge (by omega : 5 ≤ i)))

theorem freq_small (hn : 100 ≤ n) (k : ℕ) : freq n k ≤ 1/(n:ℝ) := by
  have hc : c (n+k) ≤ 1 := by
    apply le_trans _ (cHigh (by omega : 100 ≤ n+k)).le
    exact le_mul_of_one_le_left (cpos (by omega)).le (by exact_mod_cast
      (show 1 ≤ n+k by omega))
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [freq,ψ,div_le_div_iff₀ (dr (by omega)) hp,one_mul]
  apply le_trans _ (dscale (by omega))
  have hnk : (n:ℝ) ≤ ↑(n+k:ℕ) := by exact_mod_cast Nat.le_add_right n k
  nlinarith

theorem freq_drop (hn : 100 ≤ n) (k : ℕ) :
    ((n:ℝ)+1) * freq n (k+1) ≤ freq n k := by
  have hc : (n:ℝ)*c (n+k) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right n k)
      (cpos (by omega : 2 ≤ n+k)).le) (cHigh (by omega)).le
  rw [freq,freq,← Nat.add_assoc,psi_succ (by omega),ψ,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (dr (by omega)).le

theorem total_radius (hn : 100 ≤ n) (k : ℕ) :
    (∑ i ∈ range k, 1 / freq n i) * freq n k ≤ 1/(n:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  induction k with
  | zero => simp
  | succ k ih =>
    have hw : 0 ≤ ∑ i ∈ range k, 1 / freq n i :=
      sum_nonneg fun j _ => (one_div_pos.mpr (freq_pos hn j)).le
    have hd := freq_drop hn k
    rw [sum_range_succ]
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+1 by positivity)
    rw [mul_left_comm]
    apply le_trans (mul_le_mul_of_nonneg_left hd
      (add_nonneg hw (one_div_pos.mpr (freq_pos hn k)).le))
    rw [add_mul,one_div_mul_cancel (freq_pos hn k).ne',add_mul (n:ℝ),one_mul,
        mul_one_div_cancel hp.ne']
    linarith

#print axioms freq_drop
#print axioms total_radius
end
end E68.Ripple
