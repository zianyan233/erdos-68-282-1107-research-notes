import TransSharp
import TransUnit

namespace E68.Transfer.Sharp
open E68.Differences E68.Quad
set_option maxHeartbeats 1320000

theorem cost {n h l : ℕ} (hu : h+l ≤ n+1) :
    h.factorial * u n h l ≤ (2*n+1)*4^n * n.factorial := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos n)
  refine (uCost _ _ _).trans ((Nat.factorial_le (by omega : n+h+l ≤ n+n+1)).trans ?_)
  rw [Nat.factorial_succ]
  refine (Nat.mul_le_mul_left _ (double n)).trans (le_of_eq ?_)
  ring

theorem combined_cost {n h : ℕ} (hh : h+h ≤ n) (k : ℕ) :
    h.factorial * A n h k ≤ (k+1)*((2*n+1)*4^n * n.factorial) := by
  rw [A,mul_add,mul_left_comm,add_mul,one_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left k (cost (by omega))) (cost (by omega))

theorem accuracy {n h k : ℕ} (hn : 2 ≤ n) (hh : h+h ≤ n) (ho : Odd h) (hk : 1 ≤ k) :
    0 < (B n h k:ℝ) - A n h k * c n ∧
    h.factorial * ((B n h k:ℝ)-A n h k*c n) ≤
      2*k+((k:ℝ)+1)*((2*n+1)*4^n) := by
  have hj := J_bounds hn
  have he : h.factorial * ((B n h k:ℝ)-A n h k*c n) =
      (k*Δ h (r 1) (n+h) - Δ (h+1) (r 1) (n+h)) + (h.factorial*A n h k:ℝ)*J n := by
    have hs := shifted (h:=h) le_rfl n
    have ht := shifted (le_refl h |>.trans (Nat.le_succ _)) n
    rw [ho.neg_one_pow] at hs
    rw [pow_succ,ho.neg_one_pow] at ht
    rw [J,B,A];push_cast;linear_combination -(k:ℝ)*hs - ht
  have h0 : 0 < Δ h (r 1) (n+h) := r_posdif (by decide) _ _
  have h1 : 0 < Δ (h+1) (r 1) (n+h) := r_posdif (by decide) _ _
  constructor
  · have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    have h2 : 0 < k*Δ h (r 1) (n+h) - Δ (h+1) (r 1) (n+h) := by
      rw [Δsucc]
      linarith only [le_mul_of_one_le_left h0.le hk',r_posdif (by decide : 1 ≤ 1) h (n+h+1)]
    exact pos_of_mul_pos_right (he.symm ▸
      add_pos_of_pos_of_nonneg h2 (mul_nonneg (by positivity) hj.1.le) :
      0 < h.factorial * ((B n h k:ℝ)-A n h k*c n)) (by positivity)
  rw [he]
  refine add_le_add ?_ ?_
  · linarith only [h1,mul_le_mul_of_nonneg_left (δ_two (n+h) h) (Nat.cast_nonneg (α:=ℝ) k)]
  have ht : (h.factorial:ℝ)*A n h k ≤ ((k:ℝ)+1)*((2*n+1)*4^n*n.factorial) := by
    exact_mod_cast combined_cost hh k
  refine (mul_le_mul_of_nonneg_right ht hj.1.le).trans ?_
  rw [←mul_assoc,mul_assoc]
  exact mul_le_of_le_one_right (by positivity) hj.2

theorem uniform {n h : ℕ} (hn : 4^24 ≤ n) (hh : h+h ≤ n) (ho : Odd h) :
    ∃ a b k : ℕ, 1 ≤ k ∧ k ≤ 4*n ∧ b.Coprime (d n) ∧ (a+b).Coprime (d n) ∧
      h.factorial*a ≤ (k+1)*((2*n+1)*4^n * n.factorial) ∧
      0 < (b:ℝ) - a * c n ∧
      h.factorial*((b:ℝ)-a*c n) ≤ 2*k+((k:ℝ)+1)*((2*n+1)*4^n) := by
  obtain ⟨k,hk,hk',hc,hd⟩ := avoid (h:=h) hn
  exact ⟨A n h k,B n h k,k,hk,hk',hc,hd,combined_cost hh k,accuracy (by omega) hh ho hk⟩

#print axioms combined_cost
#print axioms accuracy
#print axioms uniform
end E68.Transfer.Sharp
