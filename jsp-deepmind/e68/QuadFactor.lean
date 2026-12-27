import DiffTail

/- J 的阶乘倒数正性区域。D = 1 − 前移。 -/
namespace E68.Quad
open Nat E68.Differences
noncomputable section
set_option maxHeartbeats 700000

def f (n : ℕ) : ℝ := 1 / (n.factorial:ℝ)
def F (n h : ℕ) := Δ h f n

theorem scaled (v : ℕ → ℝ) (n h : ℕ) (a : ℝ) :
    Δ (h+1) (fun i => ((i:ℝ)+a)*v i) n =
      ((n:ℝ)+a)*Δ (h+1) v n - (↑h+1)*Δ h v (n+1) := by
  induction h generalizing n with
  | zero => simp only [Δ, Nat.cast_add, Nat.cast_zero, Nat.cast_one]; ring
  | succ h ih =>
    rw [Δsucc (h+1), ih, ih, Δsucc (h+1), Δsucc h v (n+1)]
    push_cast
    ring

theorem F_rel (n h : ℕ) :
    F n (h+1) = ((n:ℝ)+1)*F (n+1) (h+1) - (↑h+1)*F (n+2) h := by
  have eq : (fun i : ℕ => ((i:ℝ)+1) * f (i+1)) = f := by
    funext j
    unfold f
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  have hs := scaled (fun j => f (j+1)) n h 1
  rw [eq, shift, shift] at hs
  exact hs

theorem F_succ (n h : ℕ) : F n (h+1) = F n h - F (n+1) h := rfl

theorem F_bound {n h : ℕ} (hn : 1 ≤ n) (hh : 4*h ≤ n*n) :
    0 < F n h ∧ ((n:ℝ)+2)*F (n+1) h ≤ 2*F n h := by
  induction h generalizing n with
  | zero =>
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    change 0 < f n ∧ ((n:ℝ)+2)*f (n+1) ≤ 2*f n
    unfold f
    rw [Nat.factorial_succ]
    push_cast
    constructor
    · positivity
    field_simp
    linarith
  | succ h ih =>
    have hh' : 4*h ≤ n*n := by omega
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hinc : n*n ≤ (n+1)*(n+1) := Nat.mul_le_mul (by omega) (by omega)
    obtain ⟨hpos,hupper⟩ := ih hn hh'
    obtain ⟨hpos',hupper'⟩ := ih (show 1 ≤ n+1 by omega) (hh'.trans hinc)
    have hpos'' := (ih (show 1 ≤ n+2 by omega)
      (hh'.trans (Nat.mul_le_mul (by omega) (by omega)))).1
    rw [Nat.cast_add, Nat.cast_one] at hupper'
    have hc : 4*((h:ℝ)+1) ≤ (n:ℝ)*n := by exact_mod_cast hh
    constructor
    · rw [F_succ]
      nlinarith
    · have hu : ((n:ℝ)+1)*F (n+2) h ≤ 2*F (n+1) (h+1) := by
        rw [F_succ]; linarith
      have hq : 2*((h:ℝ)+1)*F (n+2) h ≤ (n:ℝ)*F (n+1) (h+1) := by
        nlinarith [mul_le_mul_of_nonneg_right hc hpos''.le,
          mul_le_mul_of_nonneg_left hu hn'.le]
      rw [F_rel n h]
      linarith

theorem F_back {n h : ℕ} (hn : 1 ≤ n) (hh : 4*h ≤ n*n) :
    (n:ℝ)*F (n+1) h ≤ 2*F n (h+1) := by
  rw [F_succ]
  linarith [(F_bound hn hh).2]

theorem F_lower {n h : ℕ} (hn : 1 ≤ n) (hh : 4*h ≤ n*n) :
    ((n:ℝ)/((n:ℝ)+2))^h * f n ≤ F n h := by
  induction h with
  | zero => rw [pow_zero, one_mul]; exact le_rfl
  | succ h ih =>
    have hu : 4*h ≤ n*n := by omega
    rw [_root_.pow_succ', mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (ih hu) (by positivity)) ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), F_succ]
    linarith [(F_bound hn hu).2]

end
#print axioms F_rel
#print axioms F_bound
#print axioms F_lower
end E68.Quad
