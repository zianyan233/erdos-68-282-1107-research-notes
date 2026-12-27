import Hyperbola
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
namespace E68.Crown
open Finset

def twins (s : Finset ℕ) (d : ℕ) := s.filter (fun k => k+d+1 ∈ s)
def alone (s : Finset ℕ) (h : ℕ) :=
  s.filter (fun k => ∀ d ∈ range h, k+d+1 ∉ s)
variable {n h : ℕ} {s : Finset ℕ}

theorem block (hs : s ⊆ range n) :
    (alone s h).card * h ≤ n+h := by
  have hf (x : ℕ × ℕ) (hx : x ∈ (alone s h) ×ˢ range h) :
      x.1 ∈ s ∧ (∀ d < h, x.1+d+1 ∉ s) ∧ x.2 < h := by
    simpa [alone,and_assoc] using hx
  have hu (x y : ℕ × ℕ) (hx : x ∈ (alone s h) ×ˢ range h)
      (hy : y ∈ (alone s h) ×ˢ range h)
      (he : x.1+x.2 = y.1+y.2) : x.1 ≤ y.1 := by
    obtain ⟨hsx,_,_⟩ := hf x hx
    obtain ⟨_,hb,hb'⟩ := hf y hy
    by_contra h
    have hh := hb (x.1-y.1-1) (by omega)
    rw [show y.1+(x.1-y.1-1)+1=x.1 by omega] at hh
    exact hh hsx
  have ht : ((alone s h) ×ˢ range h).card ≤ (range (n+h)).card := by
    apply card_le_card_of_injOn (fun x : ℕ × ℕ => x.1+x.2)
    · intro x hx
      obtain ⟨hm,_,hk⟩ := hf x hx
      exact mem_range.mpr (Nat.add_lt_add (mem_range.mp (hs hm)) hk)
    · intro x hx y hy he
      change x.1+x.2 = y.1+y.2 at he
      have h1 := hu x y hx hy he
      have h2 := hu y x hy hx he.symm
      exact Prod.ext (by omega) (by omega)
  simpa using ht

theorem pack (hs : s ⊆ range n) (h : ℕ) :
    h * s.card ≤ n+h + h * ∑ d ∈ range h,(twins s d).card := by
  have he : s ⊆ alone s h ∪ (range h).biUnion (twins s) := by
    intro k hk
    by_cases ht : ∀ d ∈ range h, k+d+1 ∉ s
    · exact mem_union_left _ (mem_filter.mpr ⟨hk,ht⟩)
    push Not at ht
    obtain ⟨d,hd,hv⟩ := ht
    exact mem_union_right _ (mem_biUnion.mpr ⟨d,hd,mem_filter.mpr ⟨hk,hv⟩⟩)
  have hv := (card_le_card he).trans (card_union_le _ _)
  have hb := hv.trans (Nat.add_le_add_left card_biUnion_le _)
  apply (Nat.mul_le_mul_left h hb).trans
  rw [Nat.mul_add,Nat.mul_comm h (alone s h).card]
  exact Nat.add_le_add_right (block hs) _

theorem packed {d : ℕ} (hd : 0 < d) (hn : 4*d ≤ n) (hs : s ⊆ range n)
    (hb : ∀ g < 4*d, 8*d*d*(twins s g).card ≤ n) :
    d*s.card ≤ n := by
  have hh : (8*d*d) * (∑ g ∈ range (4*d), (twins s g).card) ≤ (4*d)*n := by
    rw [mul_sum]
    simpa using sum_le_sum (s:=range (4*d)) (fun g hg => hb g (mem_range.mp hg))
  have hm : 4*d*(∑ g ∈ range (4*d), (twins s g).card) ≤ 2*n := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*d by omega)
    nlinarith only [hh]
  nlinarith only [pack hs (4*d),hm,hn]

#print axioms block
#print axioms pack
#print axioms packed
end E68.Crown
