import TransPair
import Mathlib.Data.Nat.Choose.Bounds

namespace E68.Transfer
open E68.Quad E68.Differences
set_option maxHeartbeats 1200000

def budget (n h : ℕ) := h+1 ≤ n ∧ 4^(n+h) ≤ (n+1)^(n-(h+1))

theorem budget_of {n h L : ℕ} (hu : h+1 ≤ n)
    (hn : 4^L ≤ n+1) (hl : n+h ≤ L*(n-(h+1))) : budget n h := by
  refine ⟨hu,?_⟩
  calc
    _ ≤ 4^(L*(n-(h+1))) := Nat.pow_le_pow_right (by decide) hl
    _ ≤ _ := by rw [pow_mul];exact Nat.pow_le_pow_left hn _

theorem double (n : ℕ) :
    (n+n).factorial ≤ 4^n * (n.factorial*n.factorial) := by
  rw [← Nat.add_choose_mul_factorial_mul_factorial,mul_assoc]
  have hm := Nat.choose_le_two_pow (n+n) n
  rw [← two_mul,pow_mul,two_mul] at hm
  exact Nat.mul_le_mul_right _ hm

theorem save {n h j : ℕ} (hc : budget n h) (hj : j ≤ h+1) :
    4^h * P n j ≤ n.factorial := by
  have h1 := hc.1
  let m := n-(h+1)
  have h2 : 4^(n+h) ≤ (n+(h+1)+1)^m :=
    hc.2.trans (Nat.pow_le_pow_left (by omega) m)
  have h3 : n+(h+1)+m = n+n := by dsimp only [m];omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4^n*n.factorial by positivity)
  calc
    _ = n.factorial * P n j * 4^(n+h) := by rw [pow_add];ring
    _ ≤ (n+j).factorial * (n+(h+1)+1)^m := Nat.mul_le_mul (Psize n j) h2
    _ ≤ (n+(h+1)).factorial * (n+(h+1)+1)^m :=
      Nat.mul_le_mul_right _ (Nat.factorial_le (by omega))
    _ ≤ (n+(h+1)+m).factorial := Nat.factorial_mul_pow_le_factorial
    _ ≤ _ := by rw [h3,mul_assoc]; exact double n

theorem J_bounds {n : ℕ} (hn : 2 ≤ n) :
    0 < J n ∧ (n.factorial:ℝ) * J n ≤ 1 := by
  have hn' : 1 ≤ n := by omega
  constructor
  · have hl := J_lower hn' (by simp : 4*0 ≤ (n+1)*(n+1))
    simp only [F,Δ,f] at hl
    have hx : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hn)
    exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hl) (by positivity)
  · have hb : J n ≤ layer 1 n := by
      rw [J,r_eq (by decide),c,res_step hn' 0]
      simp only [zero_add,pow_one]
      have h2 : 0 ≤ (n.factorial:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast Nat.factorial_pos n)
      nlinarith only [mul_nonneg h2 (res_le hn' 1).1.le]
    refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (n.factorial:ℝ))).trans ?_
    have hh := r_bound (by decide : 1 ≤ 1) n
    rw [r_eq (by decide),pow_one,pow_one] at hh
    refine hh.trans ?_
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    linarith [show (1:ℝ) ≤ n by exact_mod_cast hn']

theorem δ_hi {n h : ℕ} (hh : 4 ≤ h) (hn : h ≤ n) :
    4^h * Δ h (r 1) n ≤ 2*(h:ℝ) := by
  have he := central (by decide : 1 ≤ 1) hh (n-h)
  rw [Nat.sub_add_cancel hn,pow_one] at he
  refine he.trans (mul_le_of_le_one_right (by positivity) ?_)
  rw [div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) (n-h)]

#print axioms budget_of
#print axioms save
#print axioms J_bounds
#print axioms δ_hi
end E68.Transfer
