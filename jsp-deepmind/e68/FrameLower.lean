import FrameApply

namespace E68.Frame
open Matrix Finset
noncomputable section
set_option maxHeartbeats 1450000

def linear {k : ℕ} (a : Fin k → ℤ) (b : ℤ) : ℝ :=
  (∑ j : Fin k, (a j:ℝ)*I k j.val) - b

theorem lower {k r t p q : ℕ} (hk : 1 ≤ k) (hp : 0 < p) (hq : 0 < q)
    (hc : q*t.factorial = p*r.factorial^k)
    {a : Fin k → ℤ} {b : ℤ} (ha : a ≠ 0 ∨ b ≠ 0)
    {B : ℝ} (hz : ∀ j, |(a j:ℝ)| ≤ B)
    (he : 2*q*(k:ℝ)*k.factorial*(cost r (t+1):ℝ)^(k-1)*B*(3*edge k r t) ≤ 1) :
    1/(2*q*(k.factorial:ℝ)*(cost r (t+1):ℝ)^k) ≤ |linear a b| := by
  let w : Fin (k+1) → ℤ := Fin.cons (-(q:ℤ)*b) a
  have hw : w ≠ 0 := by
    intro h
    rcases ha with ha|ha
    · apply ha;funext i
      simpa [w] using congrFun h i.succ
    · have hi := congrFun h 0
      simp [w,ha,hq.ne'] at hi
  have ht : ∀ j : Fin k, |(w j.succ:ℝ)| ≤ B := by intro j;simpa [w] using hz j
  have hl := form_bound hk hp hc hw ht
  have hh : form (col k q) w = q*linear a b := by
    simp only [form,w,Fin.cons_zero,Fin.cons_succ,col,linear,Int.cast_mul,Int.cast_neg,
      Int.cast_natCast,mul_sub,mul_sum]
    simp_rw [mul_right_comm (q:ℝ) (I k _),mul_assoc]
    ring
  rw [hh,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hl
  have ht' := cost_pos r (t+1)
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem standard (k r : ℕ) :
    ∃ p : ℕ, 0 < p ∧ 1*(k*r).factorial = p*r.factorial^k := by
  have hv : r.factorial^k ∣ (k*r).factorial := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,pow_succ,←Nat.add_choose_mul_factorial_mul_factorial (k*r) r,
        Nat.mul_assoc]
      exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul ih (dvd_refl _)) _
  obtain ⟨p,hp⟩ := hv
  have hi := Nat.factorial_pos (k*r)
  rw [hp] at hi
  exact ⟨p,Nat.pos_of_mul_pos_left hi,by rw [hp,one_mul,mul_comm]⟩

theorem standard_lower {k r : ℕ} (hk : 1 ≤ k) {a : Fin k → ℤ} {b : ℤ}
    (ha : a ≠ 0 ∨ b ≠ 0) {B : ℝ} (hz : ∀ j, |(a j:ℝ)| ≤ B)
    (he : 2*(k:ℝ)*k.factorial*(cost r (k*r+1):ℝ)^(k-1)*B*(3*edge k r (k*r)) ≤ 1) :
    1/(2*(k.factorial:ℝ)*(cost r (k*r+1):ℝ)^k) ≤ |linear a b| := by
  obtain ⟨p,hp,hc⟩ := standard k r
  simpa only [Nat.cast_one,mul_one] using lower hk hp (by decide : 0 < (1:ℕ)) hc ha hz
    (by simpa only [Nat.cast_one,mul_one] using he)

#print axioms lower
#print axioms standard
#print axioms standard_lower
end
end E68.Frame
