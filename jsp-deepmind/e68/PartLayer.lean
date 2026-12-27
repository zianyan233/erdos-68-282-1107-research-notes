import PartInject

namespace E68.Part
open Finset Classical
noncomputable section
set_option maxHeartbeats 1100000

def family (n k h : ℕ) := (range (n+1)).powerset.filter (Obj n k h)
def weight (n k h : ℕ) := ∑ I ∈ family n k h, w I
def A (n k : ℕ) := weight n k 1

theorem member {I : Finset ℕ} {n k h : ℕ} : I ∈ family n k h ↔ Obj n k h I := by
  rw [family,mem_filter,mem_powerset]
  refine ⟨And.right,fun hi => ⟨?_,hi⟩⟩
  intro t ht
  have hx : t ≤ total I := single_le_sum (f:=fun j => j) (fun _ _ => Nat.zero_le _) ht
  rw [mem_range,← hi.2.1]
  omega

theorem weight_nn (n k h : ℕ) : 0 ≤ weight n k h :=
  sum_nonneg fun I _ => (wpos I).le

theorem sub (n k h : ℕ) : weight n k h ≤ A n k := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun I _ _ => (wpos I).le)
  intro I hi
  obtain ⟨h1,h2,h3,_⟩ := member.mp hi
  exact member.mpr ⟨h1,h2,h3,fun x hx hl => by omega⟩

def pick (I : Finset ℕ) : ℕ := if hp : ∃ r, Mov I r then hp.choose else 0
def D (I : Finset ℕ) := drop1 I (pick I)
def L (I : Finset ℕ) := Last I (pick I)

theorem moves {I : Finset ℕ} {n k h : ℕ} (hi : I ∈ family (n+1) k h) (hn : tri k ≤ n) :
    Mov I (pick I) := by
  have he := move_exists (member.mp hi) (by omega)
  rw [pick,dite_eq_left he];exact he.choose_spec

theorem weight_drop {n k h : ℕ} (s : Finset (Finset ℕ)) (hn : tri k ≤ n)
    (hs : s ⊆ family (n+1) k h) (hL : ∀ I ∈ s, ∀ J ∈ s, L I ↔ L J)
    {d : ℕ} (hd : 0 < d) (hr : ∀ I ∈ s, d ≤ pick I) :
    ∑ I ∈ s, w I ≤ (1/(d:ℚ))*weight n k h := by
  have ha (I) (hi : I ∈ s) := moves (hs hi) hn
  have hinj : Set.InjOn D (s: Set (Finset ℕ)) :=
    fun I hi J hj he => unique_drop (ha I hi) (ha J hj) (hL _ hi _ hj) he
  have him : s.image D ⊆ family n k h := by
    intro K hk
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hk
    exact member.mpr (down (member.mp (hs hi)) (ha _ hi))
  calc
    _ ≤ ∑ I ∈ s, 1/(d:ℚ)*w (D I) := by
      apply sum_le_sum
      intro I hi
      rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm,D,← pay (ha _ hi)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr I hi) (wpos I).le
    _ ≤ _ := by
      rw [← mul_sum,← sum_image hinj]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg him (fun I _ _ => (wpos I).le)) (by positivity)

def rate (k h : ℕ) : ℚ :=
  1/(↑(k+2:ℕ):ℚ) + if h=k then 0 else 1/(↑(h+2:ℕ):ℚ)

theorem rate_nn (k h : ℕ) : 0 ≤ rate k h := by
  unfold rate;split <;> positivity

theorem step {n k : ℕ} (hn : tri k ≤ n) (h : ℕ) :
    weight (n+1) k h ≤ rate k h * weight n k h := by
  let s := family (n+1) k h
  have ha : (∑ I ∈ s.filter L, w I) ≤ 1/(↑(k+2:ℕ):ℚ)*weight n k h := by
    refine weight_drop _ hn (filter_subset _ _) ?_ (by omega) ?_
    · exact fun I hi J hj => iff_of_true (mem_filter.mp hi).2 (mem_filter.mp hj).2
    · intro I hi
      obtain ⟨hm,hl⟩ := mem_filter.mp hi
      exact min_last (member.mp hm) (moves hm hn) hl
  have hb : (∑ I ∈ s.filter (fun I => ¬L I), w I) ≤
      (if h=k then (0:ℚ) else 1/(↑(h+2:ℕ):ℚ))*weight n k h := by
    split
    next he =>
      have he' : s.filter (fun I => ¬L I) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro I hi
        obtain ⟨hm,hl⟩ := mem_filter.mp hi
        exact hl (must_last (member.mp hm) (moves hm hn) he)
      rw [he',sum_empty,zero_mul]
    next he =>
      refine weight_drop _ hn (filter_subset _ _) ?_ (by omega) ?_
      · exact fun I hi J hj => iff_of_false (mem_filter.mp hi).2 (mem_filter.mp hj).2
      · intro I hi
        have hm := (mem_filter.mp hi).1
        exact moved (member.mp hm) (moves hm hn)
  change (∑ I ∈ s,w I) ≤ _
  rw [← sum_filter_add_sum_filter_not s L,rate,add_mul]
  exact add_le_add ha hb

theorem descend {n k : ℕ} (hn : tri k ≤ n) (h t : ℕ) :
    weight (n+t) k h ≤ rate k h ^ t * A n k := by
  induction t with
  | zero => simpa using sub n k h
  | succ t ih =>
    rw [← Nat.add_assoc,pow_succ',mul_assoc]
    exact (step (by omega) h).trans (mul_le_mul_of_nonneg_left ih (rate_nn _ _))

end
#print axioms weight_drop
#print axioms step
#print axioms descend
end E68.Part
