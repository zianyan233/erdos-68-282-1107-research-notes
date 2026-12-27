import PartDrop

namespace E68.Part
open Finset
set_option maxHeartbeats 820000
variable {I J : Finset ℕ} {r s : ℕ}

theorem undo (hr : Mov I r) : insert r ((drop1 I r).erase (r-1)) = I := by
  have hs : r-1 ∉ I.erase r := fun hx => hr.2.2.1 (mem_of_mem_erase hx)
  rw [drop1,erase_insert hs,insert_erase hr.1]

theorem same_drop (hr : Mov I r) (hs : Mov J r) (he : drop1 I r = drop1 J r) :
    I = J := by
  have h := congrArg (fun u : Finset ℕ => insert r (u.erase (r-1))) he
  exact (undo hr).symm.trans (h.trans (undo hs))

theorem absent (hr : Mov I r) : r ∉ drop1 I r := by
  have hh := hr.2.1
  simp [drop1,show r ≠ r-1 by omega]

theorem last_le (hr : Mov I r) (hs : Mov J s) (h : Last J s)
    (he : drop1 I r = drop1 J s) : r ≤ s := by
  have hx : r-1 ∈ drop1 J s := he ▸ mem_insert_self _ _
  have h1 := hr.2.1
  have h2 := hs.2.1
  rcases mem_insert.mp hx with h3|h3
  · omega
  · obtain ⟨hne,h4⟩ := mem_erase.mp h3
    have hh := h _ h4
    omega

theorem inside_ge (hr : Mov I r) (hs : Mov J s) (h : ¬ Last J s)
    (he : drop1 I r = drop1 J s) : s ≤ r := by
  by_contra! hx
  unfold Last at h; push Not at h
  obtain ⟨t,ht,hl⟩ := h
  have ht' : t ∈ drop1 I r := by
    rw [he]
    exact mem_insert_of_mem (mem_erase.mpr ⟨by omega,ht⟩)
  have ht'' : t ∈ I := by
    rcases mem_insert.mp ht' with hj | hj
    · omega
    · exact mem_of_mem_erase hj
  have hm := filled hr ht'' hx.le hl.le
  exact absent hs (he ▸ mem_insert_of_mem (mem_erase.mpr ⟨hx.ne',hm⟩))

theorem unique_drop (hr : Mov I r) (hs : Mov J s) (h : Last I r ↔ Last J s)
    (he : drop1 I r = drop1 J s) : I = J := by
  have hh : r = s := by
    by_cases ha : Last I r
    · exact le_antisymm (last_le hr hs (h.mp ha) he) (last_le hs hr ha he.symm)
    · exact le_antisymm (inside_ge hs hr ha he.symm)
        (inside_ge hr hs (fun hl => ha (h.mpr hl)) he)
  subst s
  exact same_drop hr hs he

theorem must_last {n k h : ℕ} (hi : Obj n k h I) (hr : Mov I r) (he : h=k) :
    Last I r := by
  intro t ht
  by_contra! hx
  have hd := moved hi hr
  have h1 := hr.1
  have hh : insert t (insert r (Icc 2 h)) ⊆ I := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact ht
    rcases mem_insert.mp hz with rfl | hz
    · exact h1
    exact hi.2.2.2 z (mem_Icc.mp hz).1 (mem_Icc.mp hz).2
  have hl := card_le_card hh
  rw [card_insert_of_notMem (by simp;omega : t ∉ insert r (Icc 2 h)),
    card_insert_of_notMem (by simp;omega : r ∉ Icc 2 h),Nat.card_Icc,hi.1] at hl
  omega

def w (I : Finset ℕ) : ℚ := ∏ t ∈ I, 1/(t.factorial:ℚ)

theorem wpos (I : Finset ℕ) : 0 < w I := by
  apply prod_pos
  intro i hi;positivity

theorem pay (hr : Mov I r) : (r:ℚ)*w I = w (drop1 I r) := by
  have hs : r-1 ∉ I.erase r := fun hx => hr.2.2.1 (mem_of_mem_erase hx)
  rw [w,w,drop1,prod_insert hs,← mul_prod_erase _ _ hr.1,← mul_assoc]
  congr 1
  have hp := hr.2.1
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [Nat.succ_sub_one,Nat.succ_eq_add_one,Nat.factorial_succ,Nat.cast_mul]
  field_simp

#print axioms unique_drop
#print axioms must_last
#print axioms pay
end E68.Part
