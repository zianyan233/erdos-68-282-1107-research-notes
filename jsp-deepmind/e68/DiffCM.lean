import Tail
import Mathlib.Data.Nat.Choose.Central

/- 机制 G：用离散乘积法则证明完全单调性，不调用多重积分。 -/
namespace E68.Differences
open Nat
noncomputable section

def Δ : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f, i => f i
  | h+1, f, i => Δ h f i - Δ h f (i+1)

theorem Δsucc (h : ℕ) (f : ℕ → ℝ) (i : ℕ) : Δ (h+1) f i = Δ h f i - Δ h f (i+1) := rfl

def PosDif (f : ℕ → ℝ) : Prop := ∀ h i, 0 < Δ h f i

theorem next (h : ℕ) (f : ℕ → ℝ) (i : ℕ) :
    Δ h (fun j => f j - f (j+1)) i = Δ (h+1) f i := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih => rw [Δsucc (h+1), Δsucc, ih, ih]

theorem linear (h : ℕ) (f g : ℕ → ℝ) (i : ℕ) :
    Δ h (fun j => f j + g j) i = Δ h f i + Δ h g i := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih => simp only [Δsucc, ih]; ring

theorem shift (h : ℕ) (f : ℕ → ℝ) (i a : ℕ) :
    Δ h (fun j => f (j+a)) i = Δ h f (i+a) := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih => simp only [Δsucc, ih, show i+1+a=i+a+1 by omega]

theorem PosDif.shifted {f : ℕ → ℝ} (hf : PosDif f) (a : ℕ) :
    PosDif (fun i => f (i+a)) := fun h i => by rw [shift]; exact hf _ _

theorem PosDif.derived {f : ℕ → ℝ} (hf : PosDif f) :
    PosDif (fun i => f i - f (i+1)) := fun h i => by rw [next]; exact hf _ _

theorem prod {f g : ℕ → ℝ} (hf : PosDif f) (hg : PosDif g) :
    PosDif (fun i => f i * g i) := by
  intro h
  induction h generalizing f g with
  | zero => exact fun i => mul_pos (hf 0 i) (hg 0 i)
  | succ h ih =>
    intro i
    rw [← next]
    have he : (fun i => f i * g i - f (i+1) * g (i+1)) =
        (fun i => (f i - f (i+1))*g i + f (i+1)*(g i - g (i+1))) := by
      funext j; ring
    rw [he, linear]
    exact add_pos (ih hf.derived hg i) (ih (hf.shifted 1) hg.derived i)

theorem powers {f : ℕ → ℝ} (hf : PosDif f) {k : ℕ} (hk : 1 ≤ k) :
    PosDif (fun i => f i ^ k) := by
  induction k, hk using Nat.le_induction with
  | base => simpa only [pow_one] using hf
  | succ k _ ih => simpa only [pow_succ] using prod ih hf

theorem inv_formula (h i : ℕ) :
    Δ h (fun n => 1 / ((n:ℝ)+1)) i =
      (h.factorial:ℝ) * i.factorial / ((i+h+1).factorial:ℝ) := by
  induction h generalizing i with
  | zero =>
    simp only [Δ, Nat.factorial_zero, add_zero, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp
  | succ h ih =>
    rw [Δ, ih, ih, show i+1+h+1=i+h+1+1 by omega,
      show i+h.succ+1=i+h+1+1 by omega, Nat.factorial_succ (i+h+1),
      Nat.factorial_succ i, Nat.factorial_succ h]
    push_cast
    field_simp
    ring

theorem inv_posdif : PosDif (fun n => 1 / ((n:ℝ)+1)) := by
  intro h i
  rw [inv_formula]
  positivity

def piece (k t i : ℕ) : ℝ :=
  ((i.factorial:ℝ) / ((i+(t+1)).factorial:ℝ)) ^ k

theorem piece_zero (k i : ℕ) : piece k 0 i = (1 / ((i:ℝ)+1)) ^ k := by
  unfold piece
  rw [show i+(0+1)=i+1 by omega, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  congr 1
  field_simp

theorem piece_succ (k t i : ℕ) :
    piece k (t+1) i = piece k t i * (1 / ((↑(i+(t+1):ℕ):ℝ)+1)) ^ k := by
  unfold piece
  rw [show i+(t+1+1)=i+(t+1)+1 by omega, Nat.factorial_succ (i+(t+1)),
    Nat.cast_mul, Nat.cast_add (i+(t+1)) 1, Nat.cast_one, ← mul_pow]
  congr 1
  field_simp

theorem piece_posdif {k : ℕ} (hk : 1 ≤ k) (t : ℕ) : PosDif (piece k t) := by
  induction t with
  | zero =>
    rw [show piece k 0 = _ from funext (piece_zero k)]
    exact powers inv_posdif hk
  | succ t ih =>
    rw [show piece k (t+1) = _ from funext (piece_succ k t)]
    exact prod ih (powers (inv_posdif.shifted (t+1)) hk)

/-- 二项式正分拆，只保留一项。 -/
theorem binomBound {f : ℕ → ℝ} (hf : PosDif f) (a h i : ℕ) :
    (Nat.choose (a+h) h:ℝ) * Δ h f (i+a) ≤ f i := by
  induction a generalizing h f i with
  | zero =>
    simp only [Nat.zero_add, Nat.choose_self, Nat.cast_one, one_mul, Nat.add_zero]
    induction h with
    | zero => exact le_rfl
    | succ h ih => rw [Δ]; exact (sub_le_self _ (hf h (i+1)).le).trans ih
  | succ a ih =>
    induction h generalizing f i with
    | zero =>
      simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Δ]
      have hle : ∀ j, f (j+1) ≤ f j := by
        intro j
        exact (sub_pos.mp (show 0 < f j - f (j+1) from hf 1 j)).le
      exact (hle (i+a)).trans (by simpa [Δ] using ih hf 0 i)
    | succ h jh =>
      have h₁ := jh hf.derived i
      have h₂ := ih hf (h+1) (i+1)
      rw [next] at h₁
      rw [show i+1+a=i+a.succ by omega] at h₂
      rw [show a.succ+h.succ=(a.succ+h).succ by omega, Nat.choose_succ_succ,
        Nat.cast_add, add_mul]
      rw [show a+h.succ=a.succ+h by omega] at h₂
      linarith
end
#print axioms piece_posdif
#print axioms binomBound
end E68.Differences
