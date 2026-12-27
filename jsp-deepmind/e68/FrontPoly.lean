import FrontRank
import Mathlib.Data.Nat.Factorial.Basic

namespace E68.Front
open Polynomial
noncomputable section
set_option maxHeartbeats 1100000

def U : ℕ → ℤ[X]
  | 0 => 1
  | h+1 => U h * (X - C (h:ℤ))

def V : ℕ → ℤ[X]
  | 0 => 1
  | h+1 => V h * (X + C ((h:ℤ)+1))

theorem mon (h : ℕ) : (U h).Monic ∧ (V h).Monic := by
  induction h with
  | zero => simp [U,V]
  | succ h ih =>
    rw [U,V]
    exact ⟨ih.1.mul (monic_X_sub_C _),ih.2.mul (monic_X_add_C _)⟩

theorem deg (h : ℕ) : (U h).natDegree = h ∧ (V h).natDegree = h := by
  induction h with
  | zero => simp [U,V]
  | succ h ih =>
    rw [U,V,natDegree_mul (mon h).1.ne_zero (monic_X_sub_C _).ne_zero,
      natDegree_mul (mon h).2.ne_zero (monic_X_add_C _).ne_zero,
      natDegree_X_add_C,natDegree_X_sub_C,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem first {h : ℕ} (hh : 0 < h) : (U h).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero]
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases h0 : h=0
    · simp [U,h0]
    · rw [U,eval_mul,ih (by omega),zero_mul]

theorem second (h : ℕ) : (V h).coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero]
  induction h with
  | zero => simp [V]
  | succ h ih =>
    rw [V,eval_mul,eval_add,eval_X,eval_C,zero_add]
    exact mul_ne_zero ih (by omega)

def u (s h : ℕ) := (U h).eval (s:ℤ)
def v (s h : ℕ) := (V h).eval (s:ℤ)

theorem left_mul {s h : ℕ} (hh : h ≤ s) :
    ((s-h).factorial:ℤ) * u s h = s.factorial := by
  induction h with
  | zero => simp [u,U]
  | succ h ih =>
    rw [u,U,eval_mul,eval_sub,eval_C,eval_X,mul_left_comm]
    have he : ((s-(h+1)).factorial:ℤ) * ((s:ℤ)-h) = (s-h).factorial := by
      rw [← Nat.cast_sub (by omega : h ≤ s),mul_comm]
      have hm : (s-h) * (s-(h+1)).factorial = (s-h).factorial := by
        let n := s-(h+1)
        rw [show s-h = n+1 by dsimp only [n];omega,Nat.factorial_succ]
      exact_mod_cast hm
    rw [he,mul_comm]
    exact ih (by omega)

theorem right_mul (s h : ℕ) :
    (s.factorial:ℤ) * v s h = (s+h).factorial := by
  induction h with
  | zero => simp [v,V]
  | succ h ih =>
    rw [v,V,eval_mul,eval_add,eval_C,eval_X,← mul_assoc,← v,ih,← Nat.add_assoc,Nat.factorial_succ]
    push_cast
    ring

theorem uv_pos {s h : ℕ} (hh : h ≤ s) :
    0 < u s h ∧ 0 < v s h := by
  constructor
  · have hx : 0 < ((s-h).factorial:ℤ) * u s h := by
      rw [left_mul hh];exact_mod_cast Nat.factorial_pos _
    exact pos_of_mul_pos_right hx (by positivity)
  · have hx : 0 < (s.factorial:ℤ) * v s h := by
      rw [right_mul];exact_mod_cast Nat.factorial_pos _
    exact pos_of_mul_pos_right hx (by positivity)

theorem uv_sep {h : ℕ} (hh : 0 < h) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀, ∀ t : ℕ, 300*h^2 ≤ t →
      sep (u s h) (v s h) ((s:ℤ)^(t/4+1)) ((s:ℤ)^(4*t/5)) t := by
  obtain ⟨s₀,hs₀⟩ := Normalize.small_denominator (first hh) (second h) (deg h).1 (deg h).2 hh
  exact ⟨s₀.toNat,fun s hs t ht => hs₀ s (by omega) t ht⟩

end
#print axioms left_mul
#print axioms right_mul
#print axioms uv_sep
end E68.Front
