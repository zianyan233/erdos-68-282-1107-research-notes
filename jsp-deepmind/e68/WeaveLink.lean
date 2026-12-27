import WeaveFactor
import WeaveSum
namespace E68.Crown.Patch
open Finset
noncomputable section
set_option maxHeartbeats 1600000
variable {p : ℕ} [Fact p.Prime] {A B : ZMod p} {g h i n J : ℕ}

def tile (p : ℕ) [Fact p.Prime] (A B : ZMod p) (n g h k : ℕ) :=
  twins (twins (positions p A B n k) g) h

theorem link (k : ℕ) (hk : i ∈ tile p A B n g h k) :
    ∑ j : Ix g h, wt A B j * value p i j ^ k = 0 := by
  let x := fun a : Fin (g+1) => base p i a
  let y := fun a : Fin (h+1) => base p i (g+1+a.val)
  have hx (t : ℕ) : ∑ a, x a ^ t = groupSum p i (g+1) t :=
    Fin.sum_univ_eq_sum_range (fun a => base p i a^t) (g+1)
  have hy (t : ℕ) : ∑ a, y a ^ t = groupSum p (i+(g+1)) (h+1) t := by
    rw [groupSum,←Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro a _
    simp only [y,base,show i+1+(g+1+a.val)=i+(g+1)+1+a.val by omega]
  have hu := triple A B x y k
  rw [hx,hx,hy,hy] at hu
  have hh := hu.trans (twice p hk)
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type,wt,value,idx]
  exact hh

def terms (g h : ℕ) := Fintype.card (Ix g h) - 1
def need (g h d : ℕ) := req (terms g h) (16*d*d)
def expense (g h d : ℕ) :=
  16*d*d*(Fintype.card (Ix g h) * (need g h d * (need g h d * (3*(g+h+1)))))

theorem low {d : ℕ} (hp2 : 2 < p) (ha : A ≠ 0)
    (hp : n ≤ p) (hd : 0 < d) (hi : expense g h d ≤ n) (hj : need g h d ≤ J) :
    8*d*d*(∑ k ∈ range J,(tile p A B n g h k).card) ≤ n*J := by
  obtain ⟨a,hc,he⟩ := anchor hp2 A B ha g h
  let W := wall (node p) a n (need g h d)
  have hw : 16*d*d*W.card ≤ n :=
    (Nat.mul_le_mul_left _ (cost _ (bound (p:=p)) hp a (need g h d))).trans hi
  apply sparse_rows (fun _ => (filter_subset _ _).trans
    ((filter_subset _ _).trans (filter_subset _ _))) W hw
  intro i hi' hoc
  let L := transpose (tile p A B n g h) J i
  have hu : L ⊆ zeros (univ : Finset (Ix g h)) J (wt A B) (value p i) := by
    intro k hk
    obtain ⟨hk,ht⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hk,link k ht⟩
  by_cases hl : L.Nonempty
  · obtain ⟨k,hk⟩ := hl
    have h0 := (mem_filter.mp (mem_filter.mp (mem_filter.mp hk).2).2).2
    have h1 : i+h+1+g+1 < n := mem_range.mp (mem_filter.mp h0).1
    have hh : i+g+1+h+1 < n := by omega
    apply (Nat.mul_le_mul_left _ (card_le_card hu)).trans
    have hs : (univ : Finset (Ix g h)).card = terms g h + 1 := by
      unfold terms;rw [card_univ,Nat.sub_add_cancel]
      exact Fintype.card_pos_iff.mpr ⟨a⟩
    exact marked hs (mem_univ a) hc (enough hh hp a) (by positivity)
      hj (marked_base hh hp hoc he)
  change 16*d*d*L.card ≤ J
  rw [not_nonempty_iff_eq_empty.mp hl]
  simp

#print axioms link
#print axioms low
end
end E68.Crown.Patch
