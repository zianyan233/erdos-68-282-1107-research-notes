import FrameTail
import FrameY

namespace E68.Frame
open Finset
noncomputable section
set_option maxHeartbeats 1300000

theorem atom_top (k r s m : ℕ) :
    atom k r s k (m+1) = W r (m+1) s / (m.factorial:ℝ)^k := by
  rw [atom,Nat.factorial_succ,Nat.cast_mul,mul_pow]
  field_simp

theorem Twrap0 {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    T k r 0 k = T k r 0 0 + 1/(r.factorial:ℝ)^k := by
  rw [T,(term_sum hk r 0 k).tsum_eq_zero_add,term,zero_add,atom_top,W,Int.cast_one,add_comm]
  congr 1
  apply tsum_congr
  intro j
  rw [term,show j+1+(r+1)=j+(r+1)+1 by omega,atom_top,term]
  simp [atom,W]

theorem Twrap {k : ℕ} (hk : 1 ≤ k) (r s : ℕ) :
    T k r (s+1) k = T k r (s+1) 0 + ((s:ℝ)+1)*T k r s 0 := by
  rw [T,(term_sum hk r (s+1) k).tsum_eq_zero_add,term,zero_add,atom_top,
    root,Int.cast_zero,zero_div,zero_add]
  apply HasSum.tsum_eq
  apply ((term_sum hk r (s+1) 0).hasSum.add
    ((term_sum hk r s 0).hasSum.mul_left ((s:ℝ)+1))).congr_fun
  intro j
  rw [term,show j+1+(r+1)=j+(r+1)+1 by omega,atom_top,diff,term,term]
  simp only [atom,pow_zero,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_one]
  ring

theorem Y_I {k : ℕ} (hk : 1 ≤ k) (r l : ℕ) :
    T k r 0 l = I k l - (Y k r 0 l:ℝ)/(r.factorial:ℝ)^k := by
  rw [tail_I hk,Y,Int.cast_sum,div_eq_mul_inv (∑ x ∈ range (r+1), (↑((x:ℤ)^l*W r x 0*ratioInt k r x):ℝ)),sum_mul]
  congr 1
  apply sum_congr rfl
  intro m hm
  have hp := Nat.div_mul_cancel
    (Nat.factorial_dvd_factorial (by rw [mem_range] at hm;omega : m ≤ r))
  have he : (↑(r.factorial/m.factorial:ℕ):ℝ)*m.factorial=r.factorial := by
    exact_mod_cast hp
  simp only [W,Int.cast_mul,Int.cast_pow,Int.cast_natCast,mul_one,ratioInt]
  have hi := congrArg (fun x : ℝ => x^k) he
  rw [mul_pow] at hi
  field_simp
  rw [←hi];ring

#print axioms Twrap0
#print axioms Twrap
#print axioms Y_I
end
end E68.Frame
