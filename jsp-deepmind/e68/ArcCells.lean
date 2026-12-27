import ArcCost
import Mathlib.Data.Nat.ModEq
namespace E68.Arc
open Finset
noncomputable section
set_option maxHeartbeats 1750000

def Near (x e : ℝ) := ∃ z : ℤ, (z:ℝ)-e ≤ x ∧ x ≤ z+e

theorem dec {x y e : ℝ} (hx : Near x e) (hy : Near y e) : Near (x-y) (2*e) := by
  obtain ⟨z,hz,hz'⟩ := hx
  obtain ⟨v,hv,hv'⟩ := hy
  refine ⟨z-v,?_⟩
  push_cast
  constructor <;> linarith

theorem cardGap {s : Finset ℕ} {R : ℕ} (hr : 0 < R)
    (hp : ∀ x ∈ s, ∀ y ∈ s, x < y → R ≤ y-x → False) : s.card ≤ R := by
  have hu (x : ℕ) (hx : x ∈ s) (y : ℕ) (hy : y ∈ s)
      (he : x%R=y%R) : y ≤ x := by
    by_contra! hlt
    exact hp x hx y hy hlt (Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' hlt.le).mp he))
  rw [←card_range R]
  apply card_le_card_of_injOn (fun x => x%R)
  · exact fun x _ => mem_range.mpr (Nat.mod_lt _ hr)
  · exact fun x hx y hy he => le_antisymm (hu _ hy _ hx (Eq.symm he)) (hu _ hx _ hy he)

theorem cells {s : Finset ℕ} {R B : ℕ} {f : ℕ → ℝ} {e : ℝ}
    (hr : 0 < R) (he : e < 1)
    (ht : ∀ x ∈ s, 0 ≤ f x ∧ f x + e < B)
    (hg : ∀ x ∈ s, ∀ y ∈ s, x < y → R ≤ y-x → 2*e < f x - f y)
    (hm : ∀ x ∈ s, Near (f x) e) : s.card ≤ B*R := by
  classical
  let V (t : ℕ) := s.filter fun x => (t:ℝ)-e ≤ f x ∧ f x ≤ (t:ℝ)+e
  have h1 : s ⊆ (range B).biUnion V := by
    intro x hx
    obtain ⟨z,hz,hz'⟩ := hm x hx
    obtain ⟨hl,hu⟩ := ht x hx
    have hz0 : -1 < z := by exact_mod_cast (show (-1:ℝ) < (z:ℝ) by linarith)
    have hzz : ((z.toNat:ℕ):ℝ) = (z:ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0≤z)
    have hzB : z.toNat < B := by exact_mod_cast (show (z.toNat:ℝ) < (B:ℝ) by linarith)
    refine mem_biUnion.mpr ⟨z.toNat,mem_range.mpr hzB,mem_filter.mpr ⟨hx,?_⟩⟩
    rw [hzz]
    exact ⟨hz,hz'⟩
  apply (card_le_card h1).trans
  conv_rhs => rw [←card_range B]
  apply card_biUnion_le_card_mul
  intro t _
  apply cardGap hr
  intro x hx y hy hlt hR
  obtain ⟨hx',hxe⟩ := mem_filter.mp hx
  obtain ⟨hy',hye⟩ := mem_filter.mp hy
  linarith only [hg _ hx' _ hy' hlt hR,hxe.2,hye.1]

#print axioms cardGap
#print axioms cells
end
end E68.Arc
