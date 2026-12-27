import FrameV
import FrameShift

namespace E68.Frame
open Finset
noncomputable section
set_option maxHeartbeats 1450000

def value (k r s l : ℕ) := T k r s l + (Y k r s l:ℝ) / (r.factorial:ℝ)^k
def dot (k r s l : ℕ) := ∑ j ∈ range k, (v k r j s l:ℝ) * I k j

theorem valinc {k : ℕ} (hk : 1 ≤ k) (r s l : ℕ) :
    value k r (s+1) l = value k r s (l+1) - ((r:ℝ)+s+1)*value k r s l := by
  unfold value;rw [T_inc hk,Yinc]
  push_cast;ring

theorem valwrap0 {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    value k r 0 k = value k r 0 0 := by
  unfold value;rw [Twrap0 hk,Ywrap0 hk]
  push_cast;ring

theorem valwrap {k : ℕ} (hk : 1 ≤ k) (r s : ℕ) :
    value k r (s+1) k = value k r (s+1) 0 + ((s:ℝ)+1)*value k r s 0 := by
  unfold value;rw [Twrap hk,Ywrap hk]
  push_cast;ring

theorem evaluate {k : ℕ} (hk : 1 ≤ k) (r s l : ℕ) (hl : l < k) :
    dot k r s l = value k r s l := by
  induction s using Nat.twoStepInduction generalizing l with
  | zero =>
    rw [value,Y_I hk,sub_add_cancel,dot,sum_eq_single l]
    · simp [v]
    · intro j _ hj; simp [v,hj]
    · exact fun h => False.elim (h (mem_range.mpr hl))
  | one =>
    have hh (i : ℕ) (hi : i < k) : dot k r 0 i = value k r 0 i := by
      rw [value,Y_I hk,sub_add_cancel,dot,sum_eq_single i]
      · simp [v]
      · intro j _ hj; simp [v,hj]
      · exact fun h => False.elim (h (mem_range.mpr hi))
    rw [valinc hk,←hh _ hl,Nat.cast_zero,add_zero]
    by_cases h : l+1<k
    · rw [←hh _ h]
      unfold dot
      rw [mul_sum,←sum_sub_distrib]
      apply sum_congr rfl; intro j _
      simp only [v,ite_eq_left h]
      push_cast;ring
    · rw [show l+1=k by omega,valwrap0 hk,←hh _ hk]
      unfold dot
      rw [mul_sum,←sum_sub_distrib]
      apply sum_congr rfl; intro j _
      simp only [v,ite_eq_right h]
      push_cast;ring
  | more s ih hi =>
    rw [valinc hk,←hi _ hl]
    by_cases h : l+1<k
    · rw [←hi _ h]
      unfold dot
      rw [mul_sum,←sum_sub_distrib]
      apply sum_congr rfl; intro j _
      rw [v,ite_eq_left h]
      push_cast;ring
    · rw [show l+1=k by omega,valwrap hk,←hi _ hk,←ih _ hk]
      unfold dot
      rw [mul_sum,←sum_add_distrib,mul_sum,←sum_sub_distrib]
      apply sum_congr rfl; intro j _
      rw [v,ite_eq_right h]
      push_cast;ring

theorem version0 {k : ℕ} (hk : 1 ≤ k) (r t : ℕ) :
    0 < dot k r t 0 - (Y k r t 0:ℝ)/(r.factorial:ℝ)^k ∧
    dot k r t 0 - (Y k r t 0:ℝ)/(r.factorial:ℝ)^k < 3*edge k r t := by
  rw [evaluate hk _ _ _ hk,value,add_sub_cancel_right];exact edge0 hk r t

theorem version1 {k l : ℕ} (hl : l < k) (r t : ℕ) :
    0 < dot k r (t+1) l - (Y k r (t+1) l:ℝ)/(r.factorial:ℝ)^k ∧
    dot k r (t+1) l - (Y k r (t+1) l:ℝ)/(r.factorial:ℝ)^k < 3*edge k r t := by
  rw [evaluate (by omega) _ _ _ hl,value,add_sub_cancel_right];exact edge1 hl r t

#print axioms evaluate
#print axioms version0
#print axioms version1
end
end E68.Frame
