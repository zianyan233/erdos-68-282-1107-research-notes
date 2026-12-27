import QuadUpper
import PadeTail
namespace E68.Quad
open E68.Differences
noncomputable section
set_option maxHeartbeats 950000

def R (i h : ℕ) : ℝ := Δ h (r 1) i

theorem R_pos (i h : ℕ) : 0 < R i h := r_posdif (by decide : 1 ≤ 1) h i
theorem R_step (i h : ℕ) : R i (h+1) = R i h - R (i+1) h := rfl

theorem R_rel (i h : ℕ) :
    ((i:ℝ)+1)*R i h = ((i:ℝ)+h+3)*R (i+1) h - R (i+2) h := by
  induction h generalizing i with
  | zero =>
    have h1 := E68.Adjacent.propagate (by decide : 1 ≤ 1) i
    have h2 := E68.Adjacent.propagate (by decide : 1 ≤ 1) (i+1)
    simp only [pow_one,Nat.cast_add, Nat.cast_one] at h1 h2
    simp only [R, Δ,Nat.cast_zero]
    linarith
  | succ h ih =>
    have h1 := ih i
    have h2 := ih (i+1)
    rw [R_step, R_step (i+1), R_step (i+2)]
    push_cast at h2 ⊢
    linarith

theorem R_ratio {i h : ℕ} (hi : 24 ≤ i+1) (hh : 4*h ≤ (i+1)*(i+1)) :
    3*R i h < ((i:ℝ)+1)*R (i+1) h := by
  have hr := R_rel i h
  have hh' : 4*(h:ℝ) ≤ ((i:ℝ)+1)*(i+1) := by exact_mod_cast hh
  have hi' : (23:ℝ) ≤ i := by exact_mod_cast (show 23 ≤ i by omega)
  have hx : 3*((i:ℝ)+h+3) ≤ ((i:ℝ)+1)*(i+1) := by nlinarith
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (i:ℝ)+1)
  nlinarith only [hr, R_pos (i+2) h, mul_le_mul_of_nonneg_right hx (R_pos (i+1) h).le]

theorem J_ratio {i h : ℕ} (hi : 24 ≤ i+1) (hh : 4*h ≤ (i+1)*(i+1)) :
    ((i:ℝ)+1)*Δ h J (i+1) ≤ 3*Δ h J i := by
  have hi' : (23:ℝ) ≤ i := by exact_mod_cast (show 23 ≤ i by omega)
  have hh' : 4*h ≤ (i+1+1)*(i+1+1) := hh.trans (Nat.mul_le_mul (by omega) (by omega))
  have hu := J_upper (by omega : 10 ≤ i+1+1) hh'
  have hl := J_lower (by omega : 1 ≤ i) hh
  obtain ⟨hp,hb⟩ := F_bound (by omega : 1 ≤ i+1) hh
  have hp' := (F_bound (by omega : 1 ≤ i+1+1) hh').1
  push_cast at hu hb
  have hc : 0 ≤ Δ h J (i+1) := by
    have h1 := J_lower (by omega : 1 ≤ i+1) hh'
    push_cast at h1
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < (i:ℝ)+1+1)
    exact le_trans (mul_nonneg (by linarith) hp'.le) h1
  have h2 : 4*((i:ℝ)+1+4) ≤ 5*(i+1+2) := by linarith
  have h3 : ((i:ℝ)+1)*Δ h J (i+1) ≤ 5/2*F (i+1) h := by
    nlinarith only [hu,hb, hc, mul_le_mul_of_nonneg_right h2 hp'.le]
  have h4 : 5/2*F (i+1) h ≤ 3*Δ h J i := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (i:ℝ)+1)
    have he : 5/2*((i:ℝ)+1) ≤ 3*(i-1:ℝ) := by linarith
    nlinarith only [hl, mul_le_mul_of_nonneg_right he hp.le]
  exact h3.trans h4

theorem faster {i h : ℕ} (hi : 24 ≤ i+1) (hh : 4*h ≤ (i+1)*(i+1)) :
    ((i:ℝ)+1)*Δ (h+1) c i < ((i:ℝ)-2)*Δ h c i := by
  have hr := R_ratio hi hh
  unfold R at hr
  have hj := J_ratio hi hh
  rw [J_sub,J_sub] at hj
  rw [Δsucc]
  linarith

theorem switch {i h : ℕ} (hi : 24 ≤ i+1) (hh : 4*h ≤ (i+1)*(i+1))
    (hc : Δ h c i ≤ 0) : Δ (h+1) c i < 0 := by
  have hi' : (23:ℝ) ≤ i := by exact_mod_cast (show 23 ≤ i by omega)
  exact neg_of_mul_neg_right ((faster hi hh).trans_le
    (mul_nonpos_of_nonneg_of_nonpos (by linarith) hc)) (by positivity)

theorem R_upper (i h : ℕ) : (h:ℝ)^i * R i h ≤ 2*i.factorial := by
  induction i with
  | zero =>
    have hx := binomBound (r_posdif (by decide : 1 ≤ 1)) 0 h 0
    have hy := r_bound (by decide : 1 ≤ 1) 0
    norm_num [R] at hx hy ⊢
    linarith
  | succ i ih =>
    have ha : (h:ℝ)*R (i+1) h ≤ ((i:ℝ)+1)*R i h := by
      have h1 := R_pos (i+1) (h+1)
      rw [R_step] at h1
      nlinarith [R_rel i h,R_pos (i+1) h, Nat.cast_nonneg (α:=ℝ) i]
    rw [pow_succ, mul_assoc,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    refine (mul_le_mul_of_nonneg_left ha (by positivity)).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ (i:ℝ)+1)]

theorem R_lower (i h : ℕ) :
    (i.factorial:ℝ) ≤ ((i:ℝ)+h+2)^(i+1) * R i h := by
  induction i with
  | zero =>
    have hs := sum_diff (by decide : 1 ≤ 1) h 0
    have hl : Δ h (piece 1 0) 0 ≤ R 0 h := by
      unfold R
      rw [← hs.tsum_eq]
      exact hs.summable.le_tsum 0 (fun t _ => (piece_posdif (by decide : 1 ≤ 1) t h 0).le)
    rw [show piece 1 0 = (fun i : ℕ => 1/((i:ℝ)+1)) by
      funext j; rw [piece_zero,pow_one], inv_formula] at hl
    simp only [Nat.factorial_zero, zero_add, Nat.factorial_succ h] at hl
    push_cast at hl
    field_simp at hl
    simp only [Nat.factorial_zero,Nat.cast_one,Nat.cast_zero,zero_add,pow_one]
    linarith [R_pos 0 h]
  | succ i ih =>
    have hl : ((i:ℝ)+1)*R i h ≤ ((i:ℝ)+h+3)*R (i+1) h := by
      linarith [R_rel i h,R_pos (i+2) h]
    have hm : ((i:ℝ)+h+2)^(i+1) ≤ ((i:ℝ)+h+3)^(i+1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    rw [Nat.factorial_succ,Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      show (i:ℝ)+1+h+2=i+h+3 by ring, pow_succ]
    have hq := ih.trans (mul_le_mul_of_nonneg_right hm (R_pos i h).le)
    exact le_trans (mul_le_mul_of_nonneg_left hq (by positivity))
      (by nlinarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ ((i:ℝ)+h+3)^(i+1))])

end
#print axioms faster
#print axioms switch
#print axioms R_lower
#print axioms R_upper
end E68.Quad
