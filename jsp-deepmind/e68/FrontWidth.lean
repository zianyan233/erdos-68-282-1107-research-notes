import FrontCorner

namespace E68.Front
noncomputable section
set_option maxHeartbeats 1550000

theorem cheap {s t w l : ℕ}
    (hs : 262144 ≤ s) (ht : 1000 ≤ t) (hw : s ≤ 4*w) (hl : 9*t ≤ 10*l) :
    (H s t:ℝ)^72 ≤ (w:ℝ)^l := by
  have hw1 : 1 ≤ w := by omega
  have hw8 : 4^8 ≤ w := by norm_num;omega
  have hs8 : s^8 ≤ w^9 := by
    calc
      _ ≤ (4*w)^8 := Nat.pow_le_pow_left hw _
      _ = 4^8*w^8 := by rw [mul_pow]
      _ ≤ w*w^8 := Nat.mul_le_mul_right _ hw8
      _ = w^9 := by rw [←pow_succ']
  have hh : (s^(t/100+1))^72 ≤ w^l := by
    calc
      _ = (s^8)^(9*(t/100+1)) := by rw [←pow_mul,←pow_mul];congr 1;omega
      _ ≤ (w^9)^(9*(t/100+1)) := Nat.pow_le_pow_left hs8 _
      _ ≤ _ := by rw [←pow_mul];exact Nat.pow_le_pow_right hw1 (by omega)
  rw [H]
  exact_mod_cast hh

theorem width {s t n l : ℕ}
    (hs : 262144 ≤ s) (ht : 1000 ≤ t) (hst : 4*t ≤ s)
    (hn : s ≤ 2*n) (hl : 9*t ≤ 10*l) :
    (H s t:ℝ)^72 ≤ ((n:ℝ)+1)^l ∧ (H s t:ℝ)^72 ≤ (n.factorial:ℝ) := by
  refine ⟨?_,?_⟩
  · simpa only [Nat.cast_add,Nat.cast_one] using cheap hs ht (by omega : s ≤ 4*(n+1)) hl
  · refine (cheap hs ht (by omega : s ≤ 4*(n-t)) (by omega : 9*t ≤ 10*t)).trans ?_
    have hm := Nat.factorial_mul_pow_sub_le_factorial (Nat.sub_le n t)
    rw [show n-(n-t)=t by omega] at hm
    have hh : (n-t)^t ≤ n.factorial :=
      (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans hm
    exact_mod_cast hh

theorem near {s t n l : ℕ} {X : ℝ}
    (hs : 262144 ≤ s) (ht : 1000 ≤ t) (hst : 4*t ≤ s)
    (hn : s ≤ 2*n) (hl : 9*t ≤ 10*l)
    (hx : 0 ≤ X) (hp : point X n l ≤ H s t) :
    (H s t:ℝ)^72 * |corner X n l - point X n l| ≤ 6*(H s t:ℝ) := by
  obtain ⟨h1,h2⟩ := width hs ht hst hn hl
  have hn1 : 0 < ((n:ℝ)+1)^l := by positivity
  have hn2 : 0 < (n.factorial:ℝ) := by positivity
  have hk : 0 ≤ (H s t:ℝ) := (by unfold H;positivity)
  have hf : (H s t:ℝ)^72 * (2/((n:ℝ)+1)^l + 4/n.factorial) ≤ 6 := by
    rw [mul_add,←mul_div_assoc,←mul_div_assoc]
    have hA : (H s t:ℝ)^72 * 2 / ((n:ℝ)+1)^l ≤ 2 := by
      rw [div_le_iff₀ hn1];linarith only [h1]
    have hB : (H s t:ℝ)^72 * 4 / n.factorial ≤ 4 := by
      rw [div_le_iff₀ hn2];linarith only [h2]
    linarith only [hA,hB]
  have hpx : 0 ≤ point X n l := by unfold point;positivity
  refine (mul_le_mul_of_nonneg_left (bound_corner hx (by omega : 2 ≤ n) (by omega : 1 ≤ l))
    (by positivity : 0 ≤ (H s t:ℝ)^72)).trans ?_
  rw [mul_left_comm,mul_comm (point X n l)]
  exact mul_le_mul hf hp hpx (by norm_num)

end
#print axioms width
#print axioms near
end E68.Front
