import PoleRoot
import Tail
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals

namespace E68.Poles
open Finset
noncomputable section

def D (n : ℕ) := n.factorial - 1
def short (l : ℕ) := ∏ i ∈ Ico 2 l, D i

theorem largeD (l : ℕ) (hl : 8 ≤ l) : 2*(l+1)*(l+2) ≤ D l := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    unfold D at *
    rw [Nat.factorial_succ l]
    have hp : 1 ≤ l.factorial := Nat.factorial_pos l
    have h := Nat.mul_le_mul_left (l+1) ((Nat.le_sub_iff_add_le hp).mp ih)
    have hh : 2*(l+1+1)*(l+1+2)+1 ≤ (l+1) * (2*(l+1)*(l+2)+1) := by
      have hbase : l+1+2 ≤ (l+1)*(l+1) := by nlinarith
      nlinarith [Nat.mul_le_mul_left (2*(l+2)) hbase]
    omega

theorem nextD (l : ℕ) (hl : 8 ≤ l) : D (l+2) ≤ 2*(l+2)*D (l+1) := by
  unfold D
  rw [Nat.factorial_succ (l+1)]
  have h : 2 ≤ (l+1).factorial := (show 2 ≤ l+1 by omega).trans (Nat.self_le_factorial _)
  rw [Nat.mul_sub, mul_one]
  have hp := Nat.mul_le_mul_left (l+2) h
  apply (Nat.sub_le _ _).trans
  apply (Nat.le_sub_iff_add_le (by nlinarith)).mpr
  nlinarith

theorem shortNext (l : ℕ) (hl : 2 ≤ l) : short (l+1) = short l * D l := by
  have he : Ico 2 (l+1) = insert l (Ico 2 l) := by
    ext i
    simp only [mem_insert, mem_Ico]
    omega
  rw [short, short, he, prod_insert (by simp), mul_comm]

theorem shortLarge (l : ℕ) (hl : 8 ≤ l) : l.factorial * D (l+1) ≤ short l := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    rw [shortNext l (by omega), Nat.factorial_succ l]
    calc
      _ ≤ (l+1) * l.factorial * (2*(l+2)*D (l+1)) :=
        Nat.mul_le_mul_left _ (nextD l hl)
      _ = l.factorial * D (l+1) * (2*(l+1)*(l+2)) := by ring
      _ ≤ short l * D l := Nat.mul_le_mul ih (largeD l hl)

theorem headNext (l : ℕ) (hl : 2 ≤ l) :
    head (Icc 2 (l+1)) = head (Icc 2 l) + (d (l+1))⁻¹ := by
  have he : Icc 2 (l+1) = insert (l+1) (Icc 2 l) := by
    ext i
    simp only [mem_insert, mem_Icc]
    omega
  rw [head, head, he, sum_insert (by simp), add_comm]

theorem headRange (l : ℕ) (hl : 2 ≤ l) :
    (head (Icc 2 l):ℝ) = ∑ n ∈ range (l-1), 1 / ((n+2).factorial - 1 : ℝ) := by
  induction l, hl using Nat.le_induction with
  | base => norm_num [head, d, A, Nat.factorial]
  | succ l hl ih =>
    rw [headNext l hl, Rat.cast_add, ih, show l+1-1 = l-1+1 by omega, sum_range_succ,
        show l-1+2 = l+1 by omega]
    simp [d, A, one_div]

theorem shortCast (l : ℕ) :
    (short l : ℝ) = ∏ i ∈ (Icc 2 l).erase l, (i.factorial - 1 : ℝ) := by
  have he : (Icc 2 l).erase l = Ico 2 l := by
    ext i
    simp only [mem_erase, mem_Icc, mem_Ico]
    omega
  rw [short, he, Nat.cast_prod]
  exact Finset.prod_congr rfl (by
    intro i _
    rw [D, Nat.cast_sub (Nat.factorial_pos i), Nat.cast_one])

/-- 所有移位的归一核根，清掉既约分母后与原级数至少相隔 l!。 -/
theorem poleTail {l t : ℕ} {z : ℚ} (hl : 8 ≤ l) (hz : Root (Icc 2 l) t z) :
    (l.factorial:ℝ) < (z.den:ℝ) * (E68.Hyper.S - (z:ℝ)) := by
  have hl2 : 2 ≤ l := by omega
  obtain ⟨hdir, hden⟩ := intervalObstruction l t hl2 z hz
  rw [← shortCast] at hden
  have hlow : (l.factorial:ℝ) * (D (l+1) : ℝ) ≤ (z.den:ℝ) :=
    le_trans (by exact_mod_cast shortLarge l hl) hden
  have hD : 0 < (D (l+1) : ℝ) := by
    have h : 0 < D (l+1) := by unfold D; have := Nat.self_le_factorial (l+1); omega
    exact_mod_cast h
  have hs : (head (Icc 2 (l+1)):ℝ) ≤ E68.Hyper.S := by
    rw [headRange (l+1) (by omega)]
    apply E68.Hyper.originalSummable.sum_le_tsum
    intro i _
    have h1 : 1 < ((i+2).factorial:ℝ) := by
      have hi : 1 < (i+2).factorial := by have := Nat.self_le_factorial (i+2); omega
      exact_mod_cast hi
    exact one_div_nonneg.mpr (sub_nonneg.mpr h1.le)
  rw [headNext l hl2, Rat.cast_add] at hs
  have hz' : (z:ℝ) < (head (Icc 2 l):ℝ) := by exact_mod_cast hdir
  have he : (((d (l+1))⁻¹ : ℚ):ℝ) = (D (l+1):ℝ)⁻¹ := by
    rw [D, Nat.cast_sub (Nat.factorial_pos _), Nat.cast_one]
    simp [d,A]
  rw [he] at hs
  have ht : (D (l+1):ℝ)⁻¹ < E68.Hyper.S - (z:ℝ) := by linarith
  have hzpos : 0 < (z.den:ℝ) := by exact_mod_cast Rat.den_pos z
  have hmid : (l.factorial:ℝ) ≤ (z.den:ℝ) * (D (l+1):ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hD]
    exact hlow
  exact hmid.trans_lt (mul_lt_mul_of_pos_left ht hzpos)

#print axioms shortLarge
#print axioms poleTail
end
end E68.Poles
