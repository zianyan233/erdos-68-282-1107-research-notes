import StairWeight

namespace E68.Transfer
open E68.Quad E68.Differences
set_option maxHeartbeats 1050000

def P (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => n
  | h+2 => (n+h+1)*P n (h+1)+(h+1)*P n h

def Q (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | h+2 => (n+h+1)*Q n (h+1)+(h+1)*Q n h

theorem det (n h : ℕ) :
    (P n h:ℤ)*Q n (h+1) - (P n (h+1):ℤ)*Q n h = (-1:ℤ)^h*h.factorial := by
  induction h with
  | zero => simp [P,Q]
  | succ h ih =>
    rw [P,Q,Nat.factorial_succ,pow_succ]
    push_cast
    linear_combination -((h:ℤ)+1)*ih

theorem r_step (n : ℕ) : r 1 (n+1) + 1 = ((n:ℝ)+1) * r 1 n := by
  rw [r_eq (by decide),r_eq (by decide),layer_step (by decide) n,Nat.factorial_succ]
  push_cast;field_simp;ring

theorem Δrec (n h : ℕ) :
    Δ (h+2) (r 1) n =
      ((h:ℝ)+1)*Δ h (r 1) n - (n+h+1:ℝ)*Δ (h+1) (r 1) n := by
  have he : (fun i : ℕ => ((i:ℝ)+1)*r 1 i) = fun i => r 1 (i+1)+1 := by
    funext i;exact (r_step i).symm
  have hc (l j : ℕ) : Δ (l+1) (fun _ => 1) j = 0 := by
    induction l generalizing j with
    | zero => simp [Δ]
    | succ l ih => rw [Δsucc (l+1),ih,ih,sub_zero]
  have hx := scaled (r 1) n h 1
  rw [he,linear,shift,hc,add_zero] at hx
  rw [Δsucc (h+1),hx,Δsucc h (r 1) n];ring

theorem pair_spec (n h : ℕ) :
    P n h * r 1 n - Q n h = (-1:ℝ)^h * Δ h (r 1) n := by
  induction h using Nat.twoStepInduction with
  | zero => simp [P,Q,Δ]
  | one =>
    simp only [P,Q,Nat.cast_one,Δ,pow_one]
    linarith [r_step n]
  | more h ih ih' =>
    rw [P,Q,Δrec,pow_succ (-1:ℝ) (h+1),pow_succ]
    push_cast
    rw [pow_succ] at ih'
    linear_combination ((h:ℝ)+1)*ih + ((n:ℝ)+h+1)*ih'

theorem pair_basic {n : ℕ} (hn : 1 ≤ n) (h : ℕ) : 0 < P n h ∧ Q n h ≤ P n h := by
  induction h using Nat.twoStepInduction with
  | zero => simp [P,Q]
  | one => exact ⟨hn,hn⟩
  | more h ih ih' =>
    rw [P,Q]
    exact ⟨by have := ih.1; have := ih'.1; positivity,
      Nat.add_le_add (Nat.mul_le_mul_left _ ih'.2) (Nat.mul_le_mul_left _ ih.2)⟩

theorem Psize (n h : ℕ) :
    n.factorial * P n h ≤ (n+h).factorial := by
  induction h using Nat.twoStepInduction with
  | zero => simp [P]
  | one => rw [P,Nat.factorial_succ,mul_comm];gcongr;omega
  | more h ih ih' =>
    rw [P,Nat.mul_add,mul_left_comm,mul_left_comm n.factorial (h+1)]
    have he : (h+1)*(n+h).factorial ≤ (n+(h+1)).factorial := by
      rw [←Nat.add_assoc,Nat.factorial_succ]
      exact Nat.mul_le_mul_right _ (by omega)
    refine (Nat.add_le_add (Nat.mul_le_mul_left _ ih') ((Nat.mul_le_mul_left _ ih).trans he)).trans ?_
    rw [show n+(h+2)=n+(h+1)+1 by omega,Nat.factorial_succ]
    rw [← Nat.succ_mul]
    exact le_of_eq (by congr 1)

#print axioms det
#print axioms pair_spec
#print axioms Psize
end E68.Transfer
