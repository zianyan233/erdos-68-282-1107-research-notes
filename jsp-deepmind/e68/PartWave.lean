import PartPeak
import PartLimit

namespace E68.Part
open Finset
noncomputable section
set_option maxHeartbeats 970000

theorem half_sum (n : ℕ) : ∑ j ∈ range n,(1/2:ℚ)^j ≤ 2 := by
  have he : ∑ j ∈ range n,(1/2:ℚ)^j = 2-2*(1/2)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,pow_succ,ih];ring
  rw [he];exact sub_le_self _ (by positivity)

def swing (p q : ℚ) (k : ℕ) := (-1:ℚ)^k*(cut p q (k+1)-cut p q k)
def Z (p q : ℚ) (k : ℕ) := (-1:ℚ)^k*cut p q k

theorem swing_sum (p q : ℚ) (k : ℕ) :
    swing p q k = ∑ j ∈ range (k+2),(-1:ℚ)^k*col p q (tri k+j) := by
  rw [swing,cut,cut,seq,seq,tri_succ,Nat.add_assoc,sum_range_add,add_sub_cancel_left,mul_sum]

theorem swing_bounds {p q : ℚ} (hp : 0 ≤ p) (hq : 0 < q) {k : ℕ} (hk : 4 ≤ k) :
    peak p q k/7 ≤ swing p q k ∧ swing p q k ≤ 2*peak p q k := by
  have hr {j : ℕ} (hj : j ∈ range (k+2)) : tri k+j < tri (k+1) := by
    rw [tri_succ];have := mem_range.mp hj;omega
  rw [swing_sum]
  constructor
  · apply le_trans _ (single_le_sum
      (f:=fun j => (-1:ℚ)^k*col p q (tri k+j))
      (fun j hj => (col_sign (by omega : 1 ≤ k) (by omega) (hr hj) hp hq).le)
      (mem_range.mpr (by omega : 0 < k+2)))
    rw [Nat.add_zero,above_eq (show k ≤ tri k from tri_mono.id_le k) (tri_mono (Nat.lt_succ_self k))]
    exact (sign_bounds hp hq (le_refl _)).1
  · apply le_trans _ (mul_le_mul_of_nonneg_right (half_sum (k+2))
      (peak_pos hp hq (show 1 ≤ k by omega)).le)
    rw [sum_mul]
    apply sum_le_sum
    intro j hj
    rw [above_eq ((tri_mono.id_le k).trans (Nat.le_add_right _ _)) (hr hj)]
    exact (sign_bounds hp hq (Nat.le_add_right _ _)).2.trans (cap hp hq hk j)

theorem swing_dec {p q : ℚ} (hp : 0 ≤ p) (hq : 0 < q) {k : ℕ} (hk : 4 ≤ k) :
    swing p q (k+1) < swing p q k := by
  linarith only [(swing_bounds hp hq hk).1,
    (swing_bounds hp hq (show 4 ≤ k+1 by omega)).2,peak_down hp hq hk,
    peak_pos hp hq (show 1 ≤ k by omega)]

theorem Z_mono {p q : ℚ} (hp : 0 ≤ p) (hq : 0 < q) {k : ℕ} (hk : 4 ≤ k) :
    Z p q k < Z p q (k+2) := by
  have he : Z p q (k+2)-Z p q k = swing p q k-swing p q (k+1) := by
    rw [Z,Z,swing,swing,pow_add,pow_succ];ring
  exact sub_pos.mp (he.symm ▸ sub_pos.mpr (swing_dec hp hq hk) : 0 < Z p q (k+2)-Z p q k)

theorem Z_mono_iter {p q : ℚ} (hp : 0 ≤ p) (hq : 0 < q) {k : ℕ} (hk : 4 ≤ k) (t : ℕ) :
    Z p q k ≤ Z p q (k+2*t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact ih.trans (Z_mono hp hq (by omega)).le

end
#print axioms swing_bounds
#print axioms swing_dec
#print axioms Z_mono
#print axioms Z_mono_iter
end E68.Part
