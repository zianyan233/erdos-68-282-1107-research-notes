import Block
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! N=m+2，模数 (m+2)(m+1)。每列只保留整体几何移位后的商。 -/
namespace E68.Sparse
open Nat Finset

def K (m : ℕ) := (m+2)*(m+1)
def large (m : ℕ) := (m+2).factorial
def old (m n : ℕ) := large m / d (n+2)
def small (m n : ℕ) :=
  large m / ((n+2).factorial ^ (m/(n+2)) * d (n+2))
def F (m : ℕ) := ∑ n ∈ range (m+1), old m n
def L (m : ℕ) := ∑ n ∈ range (m+1), small m n
def Inside (m : ℕ) := ∃ b : ℕ, b ≤ m ∧ K m ∣ L m + b

theorem largeEq (m : ℕ) : large m = K m * m.factorial := by
  unfold large K
  rw [factorial_succ (m+1), factorial_succ m, mul_assoc]

theorem packs (i k : ℕ) : i.factorial^k ∣ (i*k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    exact (Nat.mul_dvd_mul_right ih i.factorial).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private theorem plusD (i k : ℕ) : ∃ u, i.factorial^k = 1 + d i * u := by
  have ha : i.factorial = 1 + d i := by
    have := i.factorial_pos
    unfold d
    omega
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨1+u+d i*u,?_⟩
    rw [pow_succ,hu,ha]
    ring

theorem column (m n : ℕ) : small m n ≡ old m n [MOD K m] := by
  let i := n+2
  let k := m/i
  have hd : 0 < d i := dpos (by unfold i; omega)
  have hp : 0 < i.factorial^k := Nat.pow_pos i.factorial_pos
  have hw : i.factorial^k ∣ m.factorial :=
    (packs i k).trans (factorial_dvd_factorial (Nat.mul_div_le _ _))
  obtain ⟨w,hw⟩ := hw
  obtain ⟨u,hu⟩ := plusD i k
  have h1 : large m = K m*w*i.factorial^k := by rw [largeEq,hw]; ring
  have h2 : large m = K m*w + K m*(w*u)*d i := by rw [h1,hu]; ring
  change large m / (i.factorial^k * d i) ≡ large m / d i [MOD K m]
  rw [← Nat.div_div_eq_div_mul, h1, Nat.mul_div_cancel _ hp, ← h1, h2,
    Nat.add_mul_div_right _ _ hd]
  exact Nat.ModEq.symm (by simp [Nat.ModEq])

theorem compress (m : ℕ) : L m ≡ F m [MOD K m] := by
  have h : ∀ r : ℕ, (∑ n ∈ range r, small m n) ≡ (∑ n ∈ range r, old m n) [MOD K m] := by
    intro r
    induction r with
    | zero => simp [Nat.ModEq]
    | succ r ih =>
      rw [sum_range_succ,sum_range_succ]
      exact ih.add (column m r)
  exact h _

theorem inside (m : ℕ) : Inside m ↔ ∃ b : ℕ, b ≤ m ∧ K m ∣ F m + b := by
  have hh (b : ℕ) : K m ∣ L m + b ↔ K m ∣ F m + b := by
    have h := (compress m).add (Nat.ModEq.refl b)
    rw [← Nat.modEq_zero_iff_dvd,← Nat.modEq_zero_iff_dvd]
    exact ⟨fun hl => h.symm.trans hl, fun hf => h.trans hf⟩
  simp only [Inside,hh]

#print axioms column
#print axioms compress
#print axioms inside
end E68.Sparse
