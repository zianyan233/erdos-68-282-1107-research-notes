import RippleGrid
import Mathlib.Algebra.BigOperators.Fin

namespace E68.Ripple
open Finset
noncomputable section
set_option maxHeartbeats 1200000

abbrev Tape (K R : ℕ) := Fin (K+1) → ZMod R
variable {n K R : ℕ}

def loadTape (n : ℕ) (u : Tape K R) : ℕ := ∑ j, jump n j.val (u j)
def shove (n x : ℕ) (u : Tape K R) : ℕ := x + loadTape n u
def pref (n x : ℕ) (u : Tape K R) (i : Fin (K+1)) : ℕ :=
  x + ∑ j, if i.val < j.val then jump n j.val (u j) else 0
def rest (n : ℕ) (u : Tape K R) (i : Fin (K+1)) : ℕ :=
  ∑ j, if j.val < i.val then jump n j.val (u j) else 0
def tune (n x : ℕ) (u : Tape K R) : Tape K R :=
  fun i => u i + ↑(mark R (pref n x u i * freq n i.val))

theorem split (n x : ℕ) (u : Tape K R) (i : Fin (K+1)) :
    shove n x u = pref n x u i + jump n i.val (u i) + rest n u i := by
  have ht : (∑ j, if j = i then jump n j.val (u j) else 0) = jump n i.val (u i) := by
    simp
  rw [shove,loadTape,pref,rest,← ht,add_assoc,add_assoc,← sum_add_distrib,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i.val j.val with h | h | h
  · simp [h,ne_of_gt (show i < j from h),h.not_gt]
  · have := Fin.ext h; subst j; simp
  · simp [h,h.not_gt,ne_of_lt (show j < i from h)]

theorem rest_bound [NeZero R] (hn : 100 ≤ n) (u : Tape K R) (i : Fin (K+1)) :
    rest n u i * freq n i.val ≤ 1/(n:ℝ) := by
  have he : (∑ j : Fin (K+1), if j.val < i.val then 1 / freq n j.val else 0) =
      ∑ j ∈ range i.val, 1 / freq n j := by
    rw [Fin.sum_univ_eq_sum_range (fun j => if j < i.val then 1 / freq n j else 0),
      ← sum_filter]
    congr 1
    ext j
    simp only [mem_filter,mem_range]
    omega
  apply le_trans _ (total_radius hn i.val)
  apply mul_le_mul_of_nonneg_right _ (freq_pos hn i.val).le
  rw [← he,rest,Nat.cast_sum]
  apply sum_le_sum
  intro j _
  by_cases h : j.val < i.val
  · simp only [h,↓reduceIte]; exact jump_cap hn j.val (u j)
  · simp [h]

#print axioms rest_bound
end
end E68.Ripple
