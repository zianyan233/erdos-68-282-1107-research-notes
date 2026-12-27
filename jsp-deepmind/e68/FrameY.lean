import FrameRoot

namespace E68.Frame
open Finset
set_option maxHeartbeats 1350000

def ratioInt (k r m : ℕ) : ℤ := (↑(r.factorial / m.factorial):ℤ)^k
def Y (k r s l : ℕ) : ℤ :=
  ∑ m ∈ range (r+1), (m:ℤ)^l * W r m s * ratioInt k r m

theorem Ydvd {s t : ℕ} (ht : t ≤ s) (k r l : ℕ) : (t.factorial:ℤ) ∣ Y k r s l := by
  apply Finset.dvd_sum
  intro m hm;rw [mem_range] at hm
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (low_dvd (by omega) ht) _) _

theorem Yinc (k r s l : ℕ) :
    Y k r (s+1) l = Y k r s (l+1) - ((r:ℤ)+s+1)*Y k r s l := by
  unfold Y
  rw [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  rw [wstep,pow_succ]
  ring

theorem ratioInt_step {r m : ℕ} (hm : m < r) (k : ℕ) :
    ((m+1:ℕ):ℤ)^k*ratioInt k r (m+1) = ratioInt k r m := by
  have he : (m+1)*(r.factorial/(m+1).factorial) = r.factorial/m.factorial := by
    apply Nat.eq_div_of_mul_eq_left (Nat.factorial_pos _).ne'
    rw [ mul_right_comm,←Nat.factorial_succ]
    exact Nat.mul_div_cancel' (Nat.factorial_dvd_factorial hm)
  rw [ratioInt,ratioInt,←mul_pow,←Nat.cast_mul,he]

theorem Ywrap_pre {k : ℕ} (hk : 1 ≤ k) (r s : ℕ) :
    Y k r s k = ∑ m ∈ range r, W r (m+1) s * ratioInt k r m := by
  rw [Y,sum_range_succ',Nat.cast_zero,zero_pow (by omega : k ≠ 0),zero_mul,zero_mul,add_zero]
  apply sum_congr rfl
  intro m hm
  rw [mul_comm _ (W _ _ _),mul_assoc,ratioInt_step (mem_range.mp hm)]

theorem Ywrap0 {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    Y k r 0 k = Y k r 0 0 - 1 := by
  rw [Ywrap_pre hk,Y,sum_range_succ]
  simp [W,ratioInt,Nat.factorial_pos]

theorem Ywrap {k : ℕ} (hk : 1 ≤ k) (r s : ℕ) :
    Y k r (s+1) k = Y k r (s+1) 0 + ((s:ℤ)+1)*Y k r s 0 := by
  rw [Ywrap_pre hk,Y,Y,mul_sum,←sum_add_distrib,sum_range_succ]
  have hx (m : ℕ) :
      (m:ℤ)^0 * W r m (s+1) * ratioInt k r m +
        ((s:ℤ)+1)*((m:ℤ)^0 * W r m s * ratioInt k r m) = W r (m+1) (s+1)*ratioInt k r m := by
    rw [diff];ring
  simp only [hx,root,zero_mul,add_zero]

#print axioms Ydvd
#print axioms Yinc
#print axioms Ywrap0
#print axioms Ywrap
end E68.Frame
