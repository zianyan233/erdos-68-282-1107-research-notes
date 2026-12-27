import BoxCount
/-! AJ：从有限表 A 的多项式像包含于 W，产生计数明确的稠密乘积关系。 -/
noncomputable section
namespace Erdos1107.Pivot
open Finset
open scoped Classical
variable {R : Type*} [CommRing R] [DecidableEq R]

def directions (D A : Finset R) (j : ℕ) :=
  (steps D j).filter (fun s => (origins A s).Nonempty)

omit [DecidableEq R] in
lemma box_image {A : Finset R} {W : Set R} {f : R → R}
    (hw : ∀ x∈A, f x∈W) {s : List R} {x : R} (hx : x ∈ origins A s) :
    Box f W s x := by
  rw [origin_mem] at hx
  induction s generalizing x with
  | nil => exact hw x hx
  | cons h s ih => exact ⟨ih hx.1, ih hx.2⟩

theorem direction_bound {D A : Finset R} (hd : ∀ x∈A, ∀ y∈A, y-x∈D) (j : ℕ) :
    A.card^(2^j) ≤ D.card^(2^j-(j+1)) * ((directions D A j).card * A.card) := by
  refine (cube_bound hd j).trans (Nat.mul_le_mul_left _ ?_)
  have eq : cubes D A j = ∑ s∈directions D A j, (origins A s).card := by
    unfold cubes directions
    refine (Finset.sum_subset (filter_subset _ _) ?_).symm
    intro s hs hn
    have hem : ¬(origins A s).Nonempty := fun h => hn (mem_filter.mpr ⟨hs,h⟩)
    exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hem)
  rw [eq]
  apply le_trans (Finset.sum_le_card_nsmul _ _ A.card _)
  · rw [smul_eq_mul]
  intro s _
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem direction_product {D A : Finset R} {W : Set R} {j : ℕ} (hj : 0<j) {c : ℕ → R}
    (hw : ∀ x∈A, (∑ i∈range (j+1), c i*x^i)∈W)
    {s : List R} (hs : s ∈ directions D A j) :
    s.length=j ∧ Balance W (2^(j-1)) (c j*(j.factorial:R)*s.prod) := by
  obtain ⟨hs',x,hx⟩ := mem_filter.mp hs
  have hl := steps_length hs'
  refine ⟨hl,?_⟩
  have hp : s≠[] := by intro h; simp [h] at hl;omega
  rw [←hl] at hw ⊢
  exact product_balance hp (box_image hw hx)

#print axioms direction_bound
#print axioms direction_product
end Erdos1107.Pivot
