import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
/-! BD §3：双表的正交差条件直接给互补的坐标数界，无须枚举线性子空间。 -/
namespace Erdos1107.Cloud
open Finset
variable {α β ι F : Type*}

lemma fibre [DecidableEq F] (X : Finset α) (x : α → F) {a : ℕ}
    (ha : (X.image x).card ≤ a) :
    ∃ S ⊆ X, X.card ≤ a*S.card ∧ ∀ u ∈ S, ∀ v ∈ S, x u=x v := by
  by_cases h : X.Nonempty
  · let f (z : F) := (X.filter fun u => x u=z).card
    obtain ⟨z,_,hz⟩ := exists_max_image (X.image x) f (h.image x)
    refine ⟨X.filter fun u => x u=z, filter_subset _ _, ?_, ?_⟩
    · calc
        _ = ∑ t ∈ X.image x, f t :=
          card_eq_sum_card_fiberwise (f:=x) (fun u hu => mem_image_of_mem _ hu)
        _ ≤ ∑ _t ∈ X.image x, f z := sum_le_sum hz
        _ = (X.image x).card * f z := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]
        _ ≤ _ := Nat.mul_le_mul_right _ ha
    · exact fun _ hu _ hv => (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
  · rw [not_nonempty_iff_eq_empty.mp h]
    exact ⟨∅, by simp⟩

def codes (I : Finset ι) (X : Finset α) (x : α → ι → F) : Prop :=
  ∀ u ∈ X, ∀ v ∈ X, (∀ i ∈ I, x u i=x v i) → u=v

variable [CommRing F] [IsDomain F] [DecidableEq F]

def orth (I : Finset ι) (X : Finset α) (Y : Finset β) (x : α → ι → F) (y : β → ι → F) : Prop :=
  ∀ u ∈ X, ∀ v ∈ X, ∀ z ∈ Y, ∀ w ∈ Y,
    ∑ i ∈ I, (x u i-x v i)*(y z i-y w i) = 0

theorem complementary (I : Finset ι) (X : Finset α) (Y : Finset β)
    (x : α → ι → F) (y : β → ι → F) {a b : ℕ}
    (hx : codes I X x) (hy : codes I Y y)
    (ha : ∀ i ∈ I, (X.image fun u => x u i).card ≤ a)
    (hb : ∀ i ∈ I, (Y.image fun z => y z i).card ≤ b)
    (h : orth I X Y x y) :
    ∃ r s : ℕ, r+s=I.card ∧ X.card ≤ a^r ∧ Y.card ≤ b^s := by
  classical
  induction I using Finset.induction_on generalizing X Y with
  | empty =>
    refine ⟨0,0,by simp,?_,?_⟩
    · rw [pow_zero,card_le_one]
      exact fun _ hu _ hv => hx _ hu _ hv (by simp)
    · rw [pow_zero,card_le_one]
      exact fun _ hz _ hw => hy _ hz _ hw (by simp)
  | @insert i I hi ih =>
    have h1 (u) (hu : u ∈ X) (v) (hv : v ∈ X) (z) (hz : z ∈ Y) (w) (hw : w ∈ Y) :=
      (sum_insert hi (f:=fun j => (x u j-x v j)*(y z j-y w j))).symm.trans
        (h u hu v hv z hz w hw)
    by_cases h2 : ∀ u ∈ X, ∀ v ∈ X, x u i=x v i
    · obtain ⟨T,hT,ht,he⟩ := fibre Y (fun z => y z i) (hb i (mem_insert_self _ _))
      have ix : codes I X x := by
        intro u hu v hv e
        apply hx u hu v hv
        intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · exact h2 _ hu _ hv
        · exact e _ hj
      have iy : codes I T y := by
        intro z hz w hw e
        apply hy z (hT hz) w (hT hw)
        intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · exact he _ hz _ hw
        · exact e _ hj
      have h3 : orth I X T x y := by
        intro u hu v hv z hz w hw
        simpa only [h2 u hu v hv,sub_self,zero_mul,zero_add] using h1 _ hu _ hv _ (hT hz) _ (hT hw)
      obtain ⟨r,s,e,hr,hs⟩ := ih X T ix iy
        (fun j hj => ha j (mem_insert_of_mem hj))
        (fun j hj => le_trans (card_le_card (image_mono _ hT)) (hb j (mem_insert_of_mem hj))) h3
      exact ⟨r,s+1,by rw [card_insert_of_notMem hi,← e,Nat.add_assoc],hr,
        ht.trans (by rw [pow_succ']; exact Nat.mul_le_mul_left b hs)⟩
    · push Not at h2
      obtain ⟨u,hu,v,hv,hne⟩ := h2
      obtain ⟨S,hS,hs,he⟩ := fibre X (fun z => x z i) (ha i (mem_insert_self _ _))
      have ix : codes I S x := by
        intro z hz w hw e
        apply hx z (hS hz) w (hS hw)
        intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · exact he _ hz _ hw
        · exact e _ hj
      have iy : codes I Y y := by
        intro z hz w hw e
        apply hy z hz w hw
        intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · have eq := h1 _ hu _ hv _ hz _ hw
          rw [sum_eq_zero (fun t ht => by rw [e t ht,sub_self,mul_zero]),add_zero] at eq
          exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr hne))
        · exact e _ hj
      have h3 : orth I S Y x y := by
        intro q hq t hT z hz w hw
        simpa only [he q hq t hT,sub_self,zero_mul,zero_add] using h1 _ (hS hq) _ (hS hT) _ hz _ hw
      obtain ⟨r,s,e,hr,ht⟩ := ih S Y ix iy
        (fun j hj => le_trans (card_le_card (image_mono _ hS)) (ha j (mem_insert_of_mem hj)))
        (fun j hj => hb j (mem_insert_of_mem hj)) h3
      exact ⟨r+1,s,by rw [card_insert_of_notMem hi,← e]; omega,
        hs.trans (by rw [pow_succ']; exact Nat.mul_le_mul_left a hr),ht⟩

theorem dot_counts (I : Finset ι) (X : Finset α) (Y : Finset β)
    (x : α → ι → F) (y : β → ι → F) {T : ℕ}
    (hx : codes I X x) (hy : codes I Y y)
    (ha : ∀ i ∈ I, (X.image fun u => x u i).card ≤ 3)
    (hb : ∀ i ∈ I, (Y.image fun z => y z i).card ≤ 2*T)
    (h : ∀ u ∈ X, ∀ z ∈ Y, ∑ i ∈ I, x u i*y z i=0) :
    ∃ r s : ℕ, r+s=I.card ∧ X.card ≤ 3^r ∧ Y.card ≤ (2*T)^s := by
  apply complementary I X Y x y hx hy ha hb
  intro u hu v hv z hz w hw
  simp_rw [sub_mul,mul_sub,sum_sub_distrib,h _ hu _ hz,h _ hv _ hz,h _ hu _ hw,h _ hv _ hw]
  simp
#print axioms fibre
#print axioms complementary
#print axioms dot_counts
end Erdos1107.Cloud
