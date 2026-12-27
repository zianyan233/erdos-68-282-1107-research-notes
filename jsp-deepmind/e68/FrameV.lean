import FrameRoot

namespace E68.Frame
set_option maxHeartbeats 1200000

def v (k r j : ℕ) : ℕ → ℕ → ℤ
  | 0,l => if j=l then 1 else 0
  | 1,l => (if l+1 < k then v k r j 0 (l+1) else v k r j 0 0)
              -((r:ℤ)+1)*v k r j 0 l
  | s+2,l =>
      (if l+1 < k then v k r j (s+1) (l+1)
       else v k r j (s+1) 0+((s:ℤ)+1)*v k r j s 0) -
        ((r:ℤ)+s+2)*v k r j (s+1) l

def cost (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | s+1 => (r+s+3)*cost r s

theorem cost_fac (r s : ℕ) : (r+2).factorial * cost r s = (r+s+2).factorial := by
  induction s with
  | zero => simp [cost]
  | succ s ih =>
    rw [cost,mul_left_comm,ih,show r+s.succ+2=r+s+2+1 by omega,Nat.factorial_succ (r+s+2)]

theorem cost_pos (r s : ℕ) : 0 < cost r s := by
  induction s with
  | zero => exact Nat.zero_lt_one
  | succ s ih => rw [cost];positivity

theorem v_bound (k r j s l : ℕ) : |v k r j s l| ≤ (cost r s:ℤ) := by
  induction s using Nat.twoStepInduction generalizing l with
  | zero =>
    rw [v,cost]; split <;> norm_num
  | one =>
    have h (i : ℕ) : |v k r j 0 i| ≤ 1 := by rw [v];split <;> norm_num
    rw [v]
    apply le_trans (abs_sub _ _)
    rw [abs_mul,abs_of_pos (by positivity : 0 < (r:ℤ)+1),cost,cost]
    push_cast
    have hu : |if l+1 < k then v k r j 0 (l+1) else v k r j 0 0| ≤ 1 := by
      split <;> apply h
    linarith [mul_le_mul_of_nonneg_left (h l) (by positivity : 0 ≤ (r:ℤ)+1)]
  | more s ih hi =>
    let c : ℤ := cost r (s+1)
    have hc : ((s:ℤ)+1)*cost r s ≤ c := by
      unfold c
      rw [cost]
      push_cast
      gcongr <;> omega
    have hu : |if l+1 < k then v k r j (s+1) (l+1)
       else v k r j (s+1) 0+((s:ℤ)+1)*v k r j s 0| ≤ 2*c := by
      split
      · have h1 : 0 ≤ c := Nat.cast_nonneg _
        have h2 : |v k r j (s+1) (l+1)| ≤ c := hi _
        linarith
      · apply le_trans (abs_add_le _ _)
        rw [abs_mul,abs_of_pos (by positivity : 0 < (s:ℤ)+1),two_mul]
        exact add_le_add (hi 0) ((mul_le_mul_of_nonneg_left (ih 0) (by positivity)).trans hc)
    rw [v]
    apply le_trans (abs_sub _ _)
    rw [abs_mul,abs_of_pos (by positivity : 0 < (r:ℤ)+s+2),cost]
    push_cast
    unfold c at hu
    linarith [mul_le_mul_of_nonneg_left (hi l) (by positivity : 0 ≤ (r:ℤ)+s+2)]

#print axioms cost_fac
#print axioms v_bound
end E68.Frame
