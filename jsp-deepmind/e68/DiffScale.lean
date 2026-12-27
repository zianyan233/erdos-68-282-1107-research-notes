import DiffRate
import SparseMod
import Mathlib.Algebra.BigOperators.Intervals

namespace E68.Differences
open Nat Finset
def factor (i : ℕ) := max 1 (i.factorial-1)
def clearing (m : ℕ) : ℕ := ∏ i ∈ range (m+1), factor i
def W (m : ℕ) := m.factorial * clearing m
def jump (m : ℕ) := (m+1)*factor (m+1)

theorem mpos (m : ℕ) : 1 ≤ factor m := le_max_left _ _
theorem Wpos (m : ℕ) : 0 < W m := Nat.mul_pos (Nat.factorial_pos _)
  (Finset.prod_pos fun i _ => mpos i)
theorem jump_le (m : ℕ) : m+1 ≤ jump m := Nat.le_mul_of_pos_right _ (mpos _)
theorem W_next (m : ℕ) : W (m+1) = W m * jump m := by
  unfold W clearing jump
  rw [Nat.factorial_succ, Finset.prod_range_succ (f:=factor) (m+1)]
  ring

theorem fact_eq {i : ℕ} (hi : 2 ≤ i) : factor i = i.factorial - 1 := by
  have := Nat.self_le_factorial i
  unfold factor
  omega

theorem paid {i m : ℕ} (hi : 2 ≤ i) (him : i ≤ m) : i.factorial - 1 ∣ W m := by
  rw [← fact_eq hi]
  apply dvd_mul_of_dvd_right
  exact Finset.dvd_prod_of_mem factor (mem_range.mpr (by omega : i < m+1))

theorem square (m : ℕ) : (W m)^2 ≤ (m.factorial)^(m+3) := by
  have hp : (clearing m)^2 ≤ (m.factorial)^(m+1) := by
    unfold clearing
    rw [sq]
    conv_lhs => rhs; rw [← Finset.prod_range_reflect factor (m+1)]
    rw [← Finset.prod_mul_distrib]
    have hb : ∀ t, factor t ≤ t.factorial := fun t => by
      unfold factor; have := t.factorial_pos; omega
    calc
      _ ≤ ∏ _i ∈ range (m+1), m.factorial := by
        refine Finset.prod_le_prod ?_
        intro i hi
        have hi' := mem_range.mp hi
        refine le_trans (Nat.mul_le_mul (hb _) (hb _)) ?_
        have hd := Nat.factorial_mul_factorial_dvd_factorial_add i (m+1-1-i)
        rw [show i + (m+1-1-i)=m by omega] at hd
        exact Nat.le_of_dvd (factorial_pos _) hd
      _ = _ := by simp
  rw [W, mul_pow, show m+3=2+(m+1) by omega, pow_add]
  exact Nat.mul_le_mul_left _ hp

theorem cost {m b : ℕ} (hm : 65536 ≤ m) (hb : b ≤ 2*jump m) :
    b * W m * (m+1).factorial ≤ (m+1).factorial^(depth m) := by
  let A := (m+1).factorial
  have ha : 2 ≤ A := (by omega : 2 ≤ m+1).trans (Nat.self_le_factorial _)
  have h1 : b * W m ≤ A * W (m+1) := by
    rw [W_next]
    calc
      _ ≤ (A * jump m) * W m :=
        Nat.mul_le_mul_right _ (hb.trans (Nat.mul_le_mul_right _ ha))
      _ = _ := by ring
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _)
  apply le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right A h1) 2)
  rw [mul_pow, mul_pow, ← pow_mul]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (square (m+1))))
  change A^2 * A^(m+1+3) * A^2 ≤ A^(depth m * 2)
  rw [← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by unfold depth; omega)

theorem enough {m b k : ℕ} (hm : 65536 ≤ m) (hb : b ≤ 2*jump m) (hk : 1 ≤ k) :
    b * W m < B k (order m) (m+m^2) := by
  have hl := cost hm hb
  have hmul : 3 * (b * W m) ≤ (m+1).factorial^(depth m) := by
    rw [mul_comm]
    exact le_trans (Nat.mul_le_mul_left _
      ((by omega : 3 ≤ m+1).trans (Nat.self_le_factorial _))) hl
  have hi : order m ≤ m + m^2 := by have := (stat hm).2.1; omega
  have hd : (m+1).factorial^(depth m) ≤ (m+m^2+order m).factorial := by
    have hx : (m+1)*depth m ≤ m+m^2+order m := by
      apply le_trans (Nat.mul_le_mul_left (m+1) (by unfold depth; omega : depth m ≤ m))
      nlinarith
    exact Nat.le_of_dvd (Nat.factorial_pos _)
      ((E68.Sparse.packs _ _).trans (Nat.factorial_dvd_factorial hx))
  have he := ((hmul.trans hd).trans (Nat.le_self_pow (by omega : k ≠ 0) _)).trans (B_low hk hi)
  have hp := B_positive hk hi
  omega

#print axioms square
#print axioms cost
#print axioms enough
end E68.Differences
