import FrameRoot

namespace E68.Frame
set_option maxHeartbeats 1350000

theorem ratio {k : ℕ} (hk : 1 ≤ k) (r t j : ℕ) :
    (r+t+1).factorial^k * (t+j).factorial ≤
      t.factorial * (r+1+(t+j)).factorial^k := by
  induction j with
  | zero =>
    rw [show r+1+(t+0)=r+t+1 by omega,mul_comm];exact le_rfl
  | succ j ih =>
    rw [←Nat.add_assoc,←Nat.add_assoc,Nat.factorial_succ (t+j),
      Nat.factorial_succ (r+1+(t+j)),mul_pow,mul_left_comm,
      mul_left_comm t.factorial]
    apply Nat.mul_le_mul _ ih
    exact le_trans (by omega : t+j+1 ≤ r+1+(t+j)+1)
      (Nat.le_self_pow (by omega) _)

theorem ratio_pow {k l : ℕ} (hl : l < k) (r t j : ℕ) :
    (r+t+1).factorial^k * (t+1+j).factorial * (r+1+(t+1+j))^l ≤
      t.factorial * (r+1+(t+1+j)).factorial^k := by
  let m := r+1+(t+j)+1
  have hi := ratio (by omega : 1 ≤ k) r t j
  have hm : (t+j+1)*m^l ≤ m^k := by
    apply le_trans _ (Nat.pow_le_pow_right (show 0 < m by unfold m;omega) hl)
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (by unfold m;omega)
  rw [show t+1+j=t+j+1 by omega,←Nat.add_assoc (r+1),Nat.factorial_succ (t+j),
    Nat.factorial_succ (r+1+(t+j)),mul_pow]
  calc
    _ = ((t+j+1)*m^l) * ((r+t+1).factorial^k * (t+j).factorial) := by unfold m;ring
    _ ≤ m^k * (t.factorial * (r+1+(t+j)).factorial^k) := Nat.mul_le_mul hm hi
    _ = _ := by unfold m;ring

noncomputable section
def atom (k r s l m : ℕ) : ℝ :=
  (m:ℝ)^l * W r m s / (m.factorial:ℝ)^k
def edge (k r t : ℕ) : ℝ := (t.factorial:ℝ)/(r+t+1).factorial^k
def column (k r s l j : ℕ) := atom k r s l (r+1+(s+j))

theorem column_pos (k r s l j : ℕ) : 0 < column k r s l j := by
  have hp := high_pos (show s ≤ s+j by omega) r
  unfold column atom
  positivity

theorem w_ratio (r s j : ℕ) :
    (W r (r+1+(s+j)) s:ℝ) = (↑(s+j).factorial:ℝ)/j.factorial := by
  rw [eq_div_iff (by positivity),mul_comm]
  exact_mod_cast high_mul r j s

theorem col_hi {k : ℕ} (hk : 1 ≤ k) (r t j : ℕ) :
    column k r t 0 j ≤ edge k r t * (1/(j.factorial:ℝ)) := by
  unfold column atom edge
  rw [w_ratio,pow_zero,one_mul]
  field_simp
  have h := ratio hk r t j
  have he : ((r+t+1).factorial:ℝ)^k * (t+j).factorial ≤
      t.factorial * ((r+1+(t+j)).factorial:ℝ)^k := by exact_mod_cast h
  linarith

theorem col_pow {k l : ℕ} (hl : l < k) (r t j : ℕ) :
    column k r (t+1) l j ≤ edge k r t * (1/(j.factorial:ℝ)) := by
  unfold column atom edge
  rw [w_ratio]
  field_simp
  have h : ((r+t+1).factorial:ℝ)^k * (t+1+j).factorial * (↑(r+1+(t+1+j):ℕ):ℝ)^l ≤
      t.factorial * ((r+1+(t+1+j)).factorial:ℝ)^k := by exact_mod_cast ratio_pow hl r t j
  linarith

#print axioms ratio_pow
#print axioms col_hi
#print axioms col_pow
end
end E68.Frame
