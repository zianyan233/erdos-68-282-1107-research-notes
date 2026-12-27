import RippleStep
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Floor.Semiring

namespace E68.Ripple
noncomputable section
set_option maxHeartbeats 900000
variable {R n : ℕ}

def cell (u : ZMod R) : ℝ := (u.val:ℝ)/R
def jump (n i : ℕ) (u : ZMod R) : ℕ := ⌊cell u / freq n i⌋₊
def mark (R : ℕ) (a : ℝ) := ⌊a*R⌋₊

theorem jump_law (hn : 100 ≤ n) (i : ℕ) (u : ZMod R) :
    jump n i u * freq n i ≤ cell u ∧
    cell u ≤ jump n i u * freq n i + 1/(n:ℝ) := by
  have hp := freq_pos hn i
  have he : 0 ≤ cell u := by unfold cell; positivity
  refine ⟨(le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg he hp.le)),?_⟩
  have ht := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (cell u / freq n i))
  rw [add_mul,one_mul] at ht
  exact ht.le.trans (add_le_add le_rfl (freq_small hn i))

variable [NeZero R]

theorem cell_lt (u : ZMod R) : cell u < 1 := by
  rw [cell,div_lt_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R)),one_mul]
  exact_mod_cast u.val_lt

theorem jump_cap (hn : 100 ≤ n) (i : ℕ) (u : ZMod R) :
    (jump n i u:ℝ) ≤ 1/freq n i :=
  (le_div_iff₀ (freq_pos hn i)).mpr ((jump_law hn i u).1.trans (cell_lt u).le)

theorem mark_law (hn : 100 ≤ n) (hR : n ≤ R) {a : ℝ} (ha : 0 ≤ a) :
    (mark R a:ℝ)/R ≤ a ∧ a ≤ (mark R a:ℝ)/R + 1/(n:ℝ) := by
  have hp : 0 < (R:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine ⟨(div_le_iff₀ hp).mpr (Nat.floor_le (by positivity)),?_⟩
  apply le_trans _ (add_le_add le_rfl (one_div_le_one_div_of_le hn' (Nat.cast_le.mpr hR)))
  rw [← add_div,le_div_iff₀ hp]
  exact (Nat.lt_floor_add_one _).le

theorem lift_cell (t : ℤ) (r : ZMod R) (h : (t:ZMod R) = r) :
    Near ((t:ℝ)/R) (cell r) 0 := by
  have hd : (R:ℤ) ∣ t - r.val := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,h,sub_self]
  obtain ⟨z,hz⟩ := hd
  have he : (t:ℝ)-r.val = R*(z:ℝ) := by exact_mod_cast hz
  refine ⟨z,?_⟩
  have hp : 0 < (R:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R)
  rw [cell, ← sub_div, he,mul_div_cancel_left₀ _ hp.ne',sub_self,abs_zero]

theorem cell_sub (r s : ZMod R) :
    Near (cell r - cell s) (cell (r-s)) 0 := by
  have h := lift_cell ((r.val:ℤ)-s.val) (r-s) (by simp)
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,sub_div] at h
  exact h

#print axioms jump_law
#print axioms lift_cell
end
end E68.Ripple
