import Tail
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat

namespace E68.Part
open Finset
set_option maxHeartbeats 950000

def total (I : Finset ℕ) := ∑ t ∈ I, t
def tri (k : ℕ) := total (Icc 2 (k+1))
def Obj (n k h : ℕ) (I : Finset ℕ) : Prop :=
  I.card = k ∧ total I = n ∧ (∀ t ∈ I, 2 ≤ t) ∧ ∀ x, 2 ≤ x → x ≤ h → x ∈ I

def Mov (I : Finset ℕ) (r : ℕ) : Prop :=
  r ∈ I ∧ 3 ≤ r ∧ r-1 ∉ I ∧ ∀ t ∈ I, r < t → t-1 ∈ I

def drop1 (I : Finset ℕ) (r : ℕ) := insert (r-1) (I.erase r)
def Last (I : Finset ℕ) (r : ℕ) := ∀ t ∈ I, t ≤ r

theorem sum_card (k : ℕ) : (Icc 2 (k+1)).card = k := by rw [Nat.card_Icc];omega

theorem up_bound {n k h : ℕ} {I : Finset ℕ} (hi : Obj n k h I) {r : ℕ}
    (hr : Last I r) : k+1 ≤ r ∨ k = 0 := by
  have hh : I ⊆ Icc 2 r := fun t ht => mem_Icc.mpr ⟨hi.2.2.1 t ht,hr t ht⟩
  have hl := card_le_card hh
  rw [hi.1,Nat.card_Icc] at hl
  omega

theorem filled {I : Finset ℕ} {r : ℕ} (hr : Mov I r)
    {s t : ℕ} (ht : t ∈ I) (hs : r ≤ s) (hle : s ≤ t) : s ∈ I := by
  induction t,hle using Nat.le_induction with
  | base => exact ht
  | succ t h ih =>
    have hi := hr.2.2.2 _ ht (by omega)
    exact ih (by simpa using hi)

theorem move_exists {n k h : ℕ} {I : Finset ℕ} (hi : Obj n k h I) (hn : tri k < n) :
    ∃ r, Mov I r := by
  let C := I.filter (fun r => 3 ≤ r ∧ r-1 ∉ I)
  have hc : C.Nonempty := by
    by_contra he
    have hp (t : ℕ) (ht : t ∈ I) (h3 : 3 ≤ t) : t-1 ∈ I := by
      by_contra hx
      exact he ⟨t,mem_filter.mpr ⟨ht,h3,hx⟩⟩
    have hs : I ⊆ Icc 2 (k+1) := by
      intro t ht
      refine mem_Icc.mpr ⟨hi.2.2.1 t ht,?_⟩
      have hu : Icc 2 t ⊆ I := by
        intro s hx
        obtain ⟨h1,h2⟩ := mem_Icc.mp hx
        clear hx
        induction t,h2 using Nat.le_induction with
        | base => exact ht
        | succ t h ih => exact ih (by simpa using hp _ ht (by omega))
      have hle := card_le_card hu
      rw [hi.1,Nat.card_Icc] at hle
      omega
    have hh := eq_of_subset_of_card_le hs (by rw [hi.1,sum_card])
    have hu : n = tri k := by rw [← hi.2.1,hh];rfl
    omega
  let r := C.max' hc
  obtain ⟨h1,h2,h3⟩ := mem_filter.mp (C.max'_mem hc)
  refine ⟨r,h1,h2,h3,?_⟩
  intro t ht hgt
  by_contra hx
  have h3' : 3 ≤ r := h2
  exact not_le.mpr hgt (C.le_max' t (mem_filter.mpr ⟨ht,by omega,hx⟩))

theorem moved {n k h : ℕ} {I : Finset ℕ} {r : ℕ} (hi : Obj n k h I)
    (hr : Mov I r) : h+2 ≤ r := by
  by_contra! hs
  have h3 := hr.2.1
  exact hr.2.2.1 (hi.2.2.2 _ (by omega) (by omega))

theorem down {n k h : ℕ} {I : Finset ℕ} {r : ℕ} (hi : Obj (n+1) k h I)
    (hr : Mov I r) : Obj n k h (drop1 I r) := by
  have hd := moved hi hr
  have h1 := hr.1
  have h2 := hr.2.1
  have h3 : r-1 ∉ I.erase r := fun he => hr.2.2.1 (mem_of_mem_erase he)
  have hk : 0 < I.card := card_pos.mpr ⟨r,h1⟩
  refine ⟨?_,?_,?_,?_⟩
  · rw [drop1,card_insert_of_notMem h3,card_erase_of_mem h1,← hi.1];omega
  · have he : r + total (I.erase r) = total I := add_sum_erase _ (fun t => t) h1
    rw [hi.2.1] at he
    rw [drop1,total,sum_insert h3]
    unfold total at he
    omega
  · intro t ht
    rcases mem_insert.mp ht with rfl | hx
    · omega
    · exact hi.2.2.1 _ (mem_of_mem_erase hx)
  · intro x hx hl
    exact mem_insert_of_mem (mem_erase.mpr ⟨by omega,hi.2.2.2 _ hx hl⟩)

theorem min_last {n k h : ℕ} {I : Finset ℕ} {r : ℕ} (hi : Obj n k h I)
    (hr : Mov I r) (hl : Last I r) : k+2 ≤ r := by
  have h1 := hr.1
  have h3 := hr.2.1
  have hx : I.erase r ⊆ Icc 2 (r-2) := by
    intro t ht
    obtain ⟨hne,ht⟩ := mem_erase.mp ht
    have hh : t ≠ r-1 := by rintro rfl;exact hr.2.2.1 ht
    exact mem_Icc.mpr ⟨hi.2.2.1 _ ht,by have := hl _ ht;omega⟩
  have he := card_le_card hx
  rw [card_erase_of_mem h1,hi.1,Nat.card_Icc] at he
  omega

#print axioms move_exists
#print axioms down
#print axioms min_last
end E68.Part
