import RoundColumn

namespace E68.Squares
open E68.Stair E68.Differences E68.Transfer E68.Hyper Finset
noncomputable section
set_option maxHeartbeats 1150000

def θ (n : ℕ) := (n.factorial:ℝ)^2*resid n 0 - G n

theorem euler_after {n : ℕ} (hn : 2 ≤ n) :
    0 < (n.factorial:ℝ) * r 1 n - G n ∧ (n.factorial:ℝ) * r 1 n - G n < 2 := by
  have hp : n.factorial ≤ U n n := by
    have h := Nat.choose_pos (by omega : n ≤ n+n)
    exact le_mul_of_one_le_left (Nat.zero_le _) h
  have hu : 0 < U n n := (Nat.factorial_pos _).trans_le hp
  have hu' : 0 < (U n n:ℝ) := by positivity
  have hh : (n.factorial:ℝ) ≤ U n n := by exact_mod_cast hp
  have hl : (G n:ℝ)*U n n ≤ n.factorial*Z n n := by
    exact_mod_cast Nat.div_mul_le_self (n.factorial * Z n n) (U n n)
  have hv : (n.factorial:ℝ)*Z n n < ((G n:ℝ)+1)*U n n := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hu).mp (show
      n.factorial*Z n n/U n n < G n + 1 from Nat.lt_succ_self _)
  have hw : (U n n:ℝ) * (n.factorial * r 1 n - G n) =
      (n.factorial:ℝ)*Z n n - G n*U n n + n.factorial * r 1 (n+n) := by
    rw [rshift];ring
  have h1 : 0 < n.factorial * r 1 (n+n) := mul_pos (by positivity) (E68.Mirror.ρpos _)
  have h2 : n.factorial * r 1 (n+n) < (U n n:ℝ) :=
    lt_of_lt_of_le (mul_lt_of_lt_one_right (by positivity)
      (by linarith [E68.Mirror.ρhalf (by omega : 2 ≤ n+n)])) hh
  constructor
  · apply pos_of_mul_pos_right _ hu'.le;linarith
  · apply lt_of_mul_lt_mul_left _ hu'.le;linarith

theorem resid_gap {n : ℕ} (hn : 2 ≤ n) :
    0 < (n.factorial:ℝ)^2*resid n 0 - n.factorial*r 1 n ∧
    (n.factorial:ℝ)^2*resid n 0 - n.factorial*r 1 n < 1 := by
  have h1 : 1 ≤ n := by omega
  constructor
  · rw [res_step h1 0,r_eq (by decide),pow_one]
    have hp := mul_pos (by positivity : 0 < (n.factorial:ℝ)^2) (res_le h1 1).1
    linarith
  · have hp := (J_bounds hn).1
    rw [E68.Quad.J,cTail] at hp
    have ht := (res_le h1 0).1
    have h2 : (n.factorial:ℝ) ≤ 2*d n := by
      rw [d_fact]
      linarith [show (2:ℝ) ≤ n.factorial by exact_mod_cast hn.trans (Nat.self_le_factorial _)]
    have hi := mul_le_mul_of_nonneg_right h2 ht.le
    have hl := mul_pos (by positivity : 0 < (n.factorial:ℝ)) hp
    rw [d_fact] at hp hi hl
    linarith [E68.Mirror.ρhalf hn]

theorem θbound {n : ℕ} (hn : 2 ≤ n) : 0 < θ n ∧ θ n < 3 := by
  unfold θ
  obtain ⟨ha,hb⟩ := euler_after hn
  obtain ⟨hc,hd⟩ := resid_gap hn
  constructor <;> linarith

#print axioms euler_after
#print axioms resid_gap
#print axioms θbound
end
end E68.Squares
