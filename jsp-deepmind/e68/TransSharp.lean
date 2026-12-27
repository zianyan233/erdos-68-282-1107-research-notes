import TransShift

namespace E68.Transfer
open E68.Differences E68.Quad
set_option maxHeartbeats 1320000

theorem uCost (n h l : ℕ) :
    n.factorial * (h.factorial * u n h l) ≤ (n+h+l).factorial := by
  rw [ufac,←mul_assoc,mul_comm n.factorial,Ufac]
  exact Psize _ _

theorem lowcost {n h l : ℕ} (hu : h+l ≤ n) :
    h.factorial * u n h l ≤ 4^n * n.factorial := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos n)
  conv => rhs; rw [mul_left_comm]
  exact (uCost _ _ _).trans ((Nat.factorial_le (by omega : n+h+l ≤ n+n)).trans (double n))

theorem δ_two (n h : ℕ) : Δ h (r 1) n ≤ 2 := by
  have hm := (diff_bound (by decide : 1 ≤ 1) h 0 n).2
  simp at hm
  exact hm.trans (mul_le_of_le_one_right (by norm_num) (by rw [← one_div,div_le_iff₀ (by positivity)];simp))

theorem sharp {n h : ℕ} (hn : 2 ≤ n) (hh : h+h ≤ n) (ho : Odd h) :
    0 < (v n h h:ℝ) - u n h h * c n ∧
    h.factorial * ((v n h h:ℝ)-u n h h*c n) ≤ 2+4^n := by
  have hj := J_bounds hn
  have he : h.factorial * ((v n h h:ℝ)-u n h h*c n) =
      Δ h (r 1) (n+h) + (h.factorial*u n h h:ℝ)*J n := by
    have hs := shifted (h:=h) le_rfl n
    rw [ho.neg_one_pow] at hs
    rw [J];linear_combination -hs
  have h0 : 0 < Δ h (r 1) (n+h) := r_posdif (by decide) _ _
  constructor
  · exact pos_of_mul_pos_right (he.symm ▸
      add_pos_of_pos_of_nonneg h0 (mul_nonneg (by positivity) hj.1.le) :
      0 < h.factorial * ((v n h h:ℝ)-u n h h*c n)) (by positivity)
  rw [he]
  refine add_le_add (δ_two _ _) ?_
  have ht : (h.factorial:ℝ)*u n h h ≤ 4^n*n.factorial := by exact_mod_cast lowcost hh
  refine (mul_le_mul_of_nonneg_right ht hj.1.le).trans ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_right (by positivity) hj.2

theorem mesh {D a b H L : ℕ} {z : ℝ} (hd : 0 < D)
    (hi : ∃ u : ℤ, (D:ℝ)*z = u)
    (hp : 0 < (b:ℝ)-a*z) (hb : (H:ℝ)*((b:ℝ)-a*z) ≤ L) :
    H ≤ D*L := by
  obtain ⟨u,hu⟩ := hi
  have he : (D:ℝ)*((b:ℝ)-a*z) = (↑((D:ℤ)*b-a*u:ℤ):ℝ) := by
    push_cast;rw [←hu];ring
  have hh := mul_pos (show (0:ℝ) < D by positivity) hp
  rw [he] at hh
  have hu' : (0:ℤ) < (D:ℤ)*b-a*u := by exact_mod_cast hh
  have hw : (1:ℝ) ≤ (D:ℝ)*((b:ℝ)-a*z) := by rw [he];exact_mod_cast (show (1:ℤ) ≤ _ by exact hu')
  have hx : (H:ℝ) ≤ D*(L:ℝ) := by
    calc
      _ ≤ (H:ℝ) * ((D:ℝ)*((b:ℝ)-a*z)) := le_mul_of_one_le_right (by positivity) hw
      _ ≤ _ := by rw [mul_left_comm];exact mul_le_mul_of_nonneg_left hb (by positivity)
  exact_mod_cast hx

theorem necessary_factorial {q : ℚ}
    (hq : (q:ℝ) = ∑' i : ℕ, 1 / (((i+2).factorial:ℝ)-1))
    {n h : ℕ} (hn : 2 ≤ n) (hh : h+h ≤ n) (ho : Odd h) :
    h.factorial ≤ q.den*stripped n*(2+4^n) := by
  obtain ⟨hp,hb⟩ := sharp hn hh ho
  exact mesh (Nat.mul_pos q.den_pos (Rat.den_pos _)) (c_integer hq hn) hp
    (by push_cast;exact hb)

#print axioms uCost
#print axioms sharp
#print axioms necessary_factorial
end E68.Transfer
