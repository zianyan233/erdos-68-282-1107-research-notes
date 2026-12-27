import PartLayer

namespace E68.Part
open Finset Classical
noncomputable section
set_option maxHeartbeats 1300000

theorem tri_succ (k : ℕ) : tri (k+1) = tri k + k+2 := by
  have he : Icc 2 (k+1+1) = insert (k+2) (Icc 2 (k+1)) := by
    ext a;simp;omega
  rw [tri,tri,total,total,he,sum_insert (by simp)]
  omega

def Hole (h : ℕ) (I : Finset ℕ) := h ∉ I ∧ ∀ j, 2 ≤ j → j < h → j ∈ I

theorem hole_exists {n l : ℕ} (hn : tri (l+1) ≤ n) {I : Finset ℕ} (hi : Obj n l 1 I) :
    ∃ j ∈ range l, Hole (j+2) I := by
  have ht : ∃ x, 2 ≤ x ∧ x ≤ l+1 ∧ x ∉ I := by
    by_contra! hx
    have hh : Icc 2 (l+1) ⊆ I :=
      fun t ht => hx _ (mem_Icc.mp ht).1 (mem_Icc.mp ht).2
    have he := eq_of_subset_of_card_le hh (by rw [hi.1,sum_card])
    have hs : tri l = n := by rw [tri,he,hi.2.1]
    rw [tri_succ] at hn
    omega
  let h := Nat.find ht
  obtain ⟨h1,h2,h3⟩ := Nat.find_spec ht
  refine ⟨h-2,mem_range.mpr (by unfold h;omega),?_⟩
  rw [Nat.sub_add_cancel (show 2 ≤ h from h1)]
  refine ⟨h3,?_⟩
  intro j hj hl
  by_contra hx
  exact (Nat.find_min ht hl) ⟨hj,by unfold h at hl;omega,hx⟩

theorem inserted {n l : ℕ} {I : Finset ℕ} {h : ℕ} (hh : 2 ≤ h)
    (hi : Obj n l 1 I) (hp : Hole h I) : Obj (n+h) (l+1) h (insert h I) := by
  refine ⟨by rw [card_insert_of_notMem hp.1,hi.1],?_,?_,?_⟩
  · rw [total,sum_insert hp.1,add_comm,← hi.2.1];rfl
  · intro x hx
    rcases mem_insert.mp hx with he|he
    · omega
    · exact hi.2.2.1 _ he
  · intro x hx hl
    rcases hl.eq_or_lt with he|he
    · exact mem_insert.mpr (Or.inl he)
    · exact mem_insert_of_mem (hp.2 _ hx he)

def cost (k h : ℕ) : ℚ := h.factorial * rate k h ^ h
def C (l : ℕ) : ℚ := ∑ j ∈ range l, cost (l+1) (j+2)

theorem charge {n l : ℕ} (hn : tri (l+1) ≤ n) (h : ℕ) (hh : 2 ≤ h) :
    (∑ I ∈ family n l 1, if Hole h I then w I else 0) ≤ cost (l+1) h*A n (l+1) := by
  classical
  let s := (family n l 1).filter (Hole h)
  have hs (I : Finset ℕ) (hi : I ∈ s) := (mem_filter.mp hi).2
  have hinj : Set.InjOn (insert h) (s: Set (Finset ℕ)) := by
    intro I hi J hj he
    have ho := congrArg (fun K => Finset.erase K h) he
    simpa [erase_insert (hs _ hi).1,erase_insert (hs _ hj).1] using ho
  have hm : s.image (insert h) ⊆ family (n+h) (l+1) h := by
    intro K hk
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hk
    exact member.mpr (inserted hh (member.mp (mem_filter.mp hi).1) (hs _ hi))
  rw [← sum_filter]
  change ∑ I ∈ s, w I ≤ _
  calc
    _ = (h.factorial:ℚ) * ∑ K ∈ s.image (insert h), w K := by
      rw [sum_image hinj,mul_sum]
      refine sum_congr rfl fun I hi => ?_
      rw [w,w,prod_insert (hs _ hi).1]
      field_simp
    _ ≤ (h.factorial:ℚ)*weight (n+h) (l+1) h := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hm
        (fun I _ _ => (wpos I).le)) (by positivity)
    _ ≤ _ := by
      rw [cost,mul_assoc]
      exact mul_le_mul_of_nonneg_left (descend hn h h) (by positivity)

theorem compare {n l : ℕ} (hn : tri (l+1) ≤ n) :
    A n l ≤ C l * A n (l+1) := by
  classical
  calc
    _ ≤ ∑ I ∈ family n l 1, ∑ j ∈ range l, if Hole (j+2) I then w I else 0 := by
      rw [A,weight]
      apply sum_le_sum
      intro I hi
      obtain ⟨j,hj,hp⟩ := hole_exists hn (member.mp hi)
      apply le_trans _ (single_le_sum (f:=fun k => if Hole (k+2) I then w I else 0)
        (fun k _ => by split <;> simp [(wpos I).le]) hj)
      simp [hp]
    _ ≤ _ := by
      rw [sum_comm,C,sum_mul]
      exact sum_le_sum fun j _ => charge hn (j+2) (by omega)

end
#print axioms hole_exists
#print axioms charge
#print axioms compare
end E68.Part
