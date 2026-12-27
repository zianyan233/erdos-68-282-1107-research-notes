import BridgeLink
namespace E68.Bridge
open E68.Quad E68.Differences E68.Transfer
noncomputable section
set_option maxHeartbeats 1750000

def I (n h l : ℕ) (a : ℤ) (m : ℕ) : ℤ :=
  (u n h l:ℤ) * a - (v n h l:ℤ) * m

theorem nontrivial (n h : ℕ) (a : ℤ) {m : ℕ} (hm : 0 < m) :
    I n h h a m ≠ 0 ∨ I n h (h+1) a m ≠ 0 := by
  have he : (u n h h:ℤ) * I n h (h+1) a m - (u n h (h+1):ℤ) * I n h h a m =
      -(-1:ℤ)^h * (n+h).choose n * m := by
    unfold I
    linear_combination -(m:ℤ) * Sharp.norm_det n h
  have hp : (0:ℤ) < (n+h).choose n := by exact_mod_cast Nat.choose_pos (Nat.le_add_right n h)
  by_cases hz : I n h h a m = 0
  · refine Or.inr ?_
    intro hu
    rw [hz,hu,mul_zero,mul_zero,sub_zero] at he
    exact (show -(-1:ℤ)^h * (n+h).choose n * m ≠ 0 by
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))) hp.ne')
        (by exact_mod_cast hm.ne')) he.symm
  · exact Or.inl hz

def F (n h l : ℕ) (x : ℝ) :=
  (den n h:ℝ) * (-1:ℝ)^l * phi n h l - num n h * K n h l * x

def row (n h : ℕ) (a : ℤ) (m : ℕ) (x : ℝ) :=
  (I n h (h+1) a m:ℝ)*F n h h x - I n h h a m * F n h (h+1) x

theorem F_eq {n h l : ℕ} (hh : h+h ≤ n) (hl : h ≤ l) (x : ℝ) :
    F n h l x = den n h * tau n h *
      (u n h l * (r 1 n - x/n.factorial) - v n h l) := by
  have hx : tau n h * (u n h l * r 1 n - v n h l) = (-1:ℝ)^l * phi n h l := by
    rw [phi]
    field_simp
    linear_combination tau n h * E68.Transfer.shifted hl n
  unfold F
  field_simp
  linear_combination -(den n h:ℝ)*n.factorial*hx + x * U_link hh l

theorem row_eq {n h : ℕ} (hh : h+h ≤ n) (a : ℤ) (m : ℕ) (x : ℝ) :
    row n h a m x = den n h * tau n h * (-1:ℝ)^h * (n+h).choose n *
      (a - (m:ℝ)*(r 1 n - x/n.factorial)) := by
  have hD : (u n h h:ℝ)*v n h (h+1) - (u n h (h+1):ℝ)*v n h h =
      (-1:ℝ)^h * (n+h).choose n := by exact_mod_cast Sharp.norm_det n h
  rw [row,F_eq hh le_rfl,F_eq hh (Nat.le_succ _)]
  unfold I;push_cast
  linear_combination (den n h:ℝ)*tau n h*(a-(m:ℝ)*(r 1 n - x/n.factorial))*hD

theorem real_row {n h : ℕ} (hn : 1 ≤ n) (hh : h+h ≤ n) (a : ℤ) (m : ℕ) :
    row n h a m (r 1 n - r 2 n) =
      den n h * tau n h * (-1:ℝ)^h * (n+h).choose n *
        (a - (m:ℝ)*c n - m * gap n 1/(n.factorial:ℝ)^2) := by
  rw [row_eq hh]
  have hs := gap_step hn 0
  rw [gap_start hn,zero_add,show 0+2=2 by rfl] at hs
  congr 1
  field_simp
  field_simp at hs
  linear_combination -(m:ℝ) * hs

theorem original {q : ℚ}
    (hq : (q:ℝ) = ∑' i : ℕ, 1 / (((i+2).factorial:ℝ)-1))
    {n h : ℕ} (hn : 2 ≤ n) (hh : h+h ≤ n) :
    ∃ a : ℤ, let m := q.den * stripped n
             (I n h h a m ≠ 0 ∨ I n h (h+1) a m ≠ 0) ∧
             row n h a m (r 1 n - r 2 n) =
               den n h * tau n h * (-1:ℝ)^h * (n+h).choose n *
                 (-(m:ℝ)*gap n 1/(n.factorial:ℝ)^2) := by
  obtain ⟨a,ha⟩ := c_integer hq hn
  refine ⟨a,nontrivial n h a (Nat.mul_pos q.den_pos (Rat.den_pos _)),?_⟩
  rw [real_row (by omega) hh,←ha,sub_self]
  ring

end
#print axioms nontrivial
#print axioms row_eq
#print axioms real_row
#print axioms original
end E68.Bridge
