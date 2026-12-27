import GroupNorm

namespace E68.Grouped
open Polynomial Finset
noncomputable section
variable {K ι : Type*} [Field K] [DecidableEq ι]
variable {s : Size K} {t : Finset ι} {z : ι → K} {i j : ι}

structure Clean (s : Size K) (t : Finset ι) (z : ι → K) : Prop where
  lo (i : ι) : i ∈ t → 0 < s.w (z i)
  hi (i : ι) : i ∈ t → s.w (z i) < 1
  sep (i j : ι) : i ∈ t → j ∈ t → i ≠ j →
    s.w (z i-z j) = max (s.w (z i)) (s.w (z j))

def grid (z : ι → K) (t : Finset ι) : K[X] := ∏ i ∈ t, (X-C (z i))
def pivot (z : ι → K) (t : Finset ι) (i : ι) :=
  (grid z (t.erase i)).eval (z i)
def vol (s : Size K) (z : ι → K) (t : Finset ι) := ∏ i ∈ t, s.w (z i)

omit [DecidableEq ι] in
theorem grid_eval (z : ι → K) (t : Finset ι) (x : K) :
    (grid z t).eval x = ∏ i ∈ t, (x-z i) := by simp [grid,eval_prod]

theorem grid_coeff (s : Size K) (h : ∀ i ∈ t, s.w (z i) ≤ 1) (n : ℕ) :
    s.w ((grid z t).coeff n) ≤ 1 := by
  induction t using Finset.induction_on generalizing n with
  | empty =>
    rw [grid,prod_empty,coeff_one]
    split <;> simp [s.one,s.zero]
  | @insert i t hi ih =>
    have h1 := h i (mem_insert_self _ _)
    have h2 := ih fun j hj => h _ (mem_insert_of_mem hj)
    rw [grid,prod_insert hi,sub_mul,coeff_sub]
    apply (s.sub _ _).trans
    refine max_le ?_ ?_
    · cases n with
      | zero => simp [s.zero]
      | succ n => rw [coeff_X_mul]; exact h2 n
    · rw [coeff_C_mul,s.mul]
      simpa [grid] using mul_le_mul h1 (h2 n) (s.nonneg _) zero_le_one

namespace Clean
variable (h : Clean s t z)
include h

omit [DecidableEq ι] in
theorem mono {u : Finset ι} (hu : u ⊆ t) : Clean s u z :=
  ⟨fun _ hi => h.lo _ (hu hi),fun _ hi => h.hi _ (hu hi),
    fun _ _ hi hj => h.sep _ _ (hu hi) (hu hj)⟩

theorem inj : Set.InjOn z ↑t := by
  intro i hi j hj he
  by_contra hn
  have ha := h.sep i j hi hj hn
  rw [he,sub_self,s.zero,max_self] at ha
  exact (h.lo j hj).ne ha

omit [DecidableEq ι] in
theorem prodpos : 0 < vol s z t := prod_pos h.lo

theorem sp (hi : i ∈ t) :
    s.w (pivot z t i) = ∏ j ∈ t.erase i, max (s.w (z i)) (s.w (z j)) := by
  rw [pivot,grid_eval,s.prod]
  exact prod_congr rfl fun j hj => h.sep i j hi (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm

theorem sp_lo (hi : i ∈ t) : s.w (z i) ^ (#t - 1) ≤ s.w (pivot z t i) := by
  rw [h.sp hi, ← card_erase_of_mem hi, ← prod_const]
  exact prod_le_prod₀ (fun _ _ => s.nonneg _) (fun _ _ => le_max_left _ _)

theorem sp_pos (hi : i ∈ t) : 0 < s.w (pivot z t i) :=
  lt_of_lt_of_le (pow_pos (h.lo i hi) _) (h.sp_lo hi)

theorem volume (hi : i ∈ t) (hj : j ∈ t) :
    vol s z (t.erase j) ≤ s.w (pivot z t i) := by
  have hh : ∀ u : Finset ι, (∏ k ∈ u, s.w (z k)) ≤
      ∏ k ∈ u, max (s.w (z i)) (s.w (z k)) :=
    fun _ => prod_le_prod₀ (fun k _ => s.nonneg _) (fun _ _ => le_max_right _ _)
  rw [h.sp hi,vol]
  rcases eq_or_ne i j with rfl|hn
  · exact hh _
  rw [← mul_prod_erase _ _ (mem_erase.mpr ⟨hn,hi⟩),
      ← mul_prod_erase _ _ (mem_erase.mpr ⟨hn.symm,hj⟩),erase_right_comm]
  exact mul_le_mul (le_max_left _ _) (hh _) (prod_nonneg fun _ _ => s.nonneg _)
    ((s.nonneg _).trans (le_max_left _ _))

theorem vol_le (hi : i ∈ t) :
    vol s z t ≤ s.w (z i) * s.w (pivot z t i) := by
  rw [vol,← mul_prod_erase t _ hi]
  exact mul_le_mul_of_nonneg_left (h.volume hi hi) (s.nonneg _)

end Clean

#print axioms Clean.volume
end
end E68.Grouped
