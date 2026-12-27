import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! BG §4：二元关系在有限格表中以活跃支撑计边；不假定格对具有有界度数。 -/
namespace Erdos1107.Cells
open Finset
variable {I J α β : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def active (A : Finset α) (S : α → Finset J) (j : J) : Finset α :=
  A.filter fun x => j ∈ S x

theorem row (A : Finset α) (S : α → Finset J) {D : ℕ}
    (h : ∀ x ∈ A, (S x).card ≤ D) :
    ∑ j, (active A S j).card ^ 2 ≤ D * A.card ^ 2 := by
  have h₁ : ∑ j, (active A S j).card ≤ A.card * D := by
    simp only [active,card_filter]
    rw [sum_comm]
    calc
      _ = ∑ x ∈ A, (S x).card := by
        apply sum_congr rfl
        intro x _
        rw [sum_boole]
        simp
      _ ≤ ∑ _ ∈ A, D := sum_le_sum h
      _ = _ := by simp
  calc
    _ ≤ ∑ j, (active A S j).card * A.card := by
      apply sum_le_sum
      intro j _
      rw [sq]
      exact Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _))
    _ = (∑ j, (active A S j).card) * A.card := (sum_mul ..).symm
    _ ≤ (A.card * D) * A.card := Nat.mul_le_mul_right _ h₁
    _ = _ := by rw [Nat.mul_comm A.card D, Nat.mul_assoc,sq]

omit [DecidableEq I] in
theorem all_rows (A : I → Finset α) (S : I → α → Finset J) {D : ℕ}
    (h : ∀ i, ∀ x ∈ A i, (S i x).card ≤ D) :
    ∑ i, ∑ j, (active (A i) (S i) j).card ^ 2 ≤ D * ∑ i, (A i).card ^ 2 := by
  rw [mul_sum]
  exact sum_le_sum fun i _ => row (A i) (S i) (h i)

theorem edges (A : I → Finset α) (B : J → Finset β)
    (S : I → α → Finset J) (T : J → β → Finset I) (E : I → J → Finset (α × β))
    {D K : ℕ} (hs : ∀ i, ∀ x ∈ A i, (S i x).card ≤ D)
    (ht : ∀ j, ∀ y ∈ B j, (T j y).card ≤ K)
    (he : ∀ i j, ∀ p ∈ E i j, p.1 ∈ A i ∧ p.2 ∈ B j ∧ j ∈ S i p.1 ∧ i ∈ T j p.2) :
    (∑ i, ∑ j, (E i j).card)^2 ≤ (D * ∑ i, (A i).card^2) * (K * ∑ j, (B j).card^2) := by
  let f (p : I × J) := (active (A p.1) (S p.1) p.2).card
  let g (p : I × J) := (active (B p.2) (T p.2) p.1).card
  have hfg : ∑ i, ∑ j, (E i j).card ≤ ∑ p, f p * g p := by
    rw [Fintype.sum_prod_type]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    change (E i j).card ≤ (active (A i) (S i) j).card * (active (B j) (T j) i).card
    rw [← card_product]
    apply card_le_card
    intro p hp
    obtain ⟨ha,hb,hs',ht'⟩ := he i j p hp
    exact mem_product.mpr ⟨mem_filter.mpr ⟨ha,hs'⟩,mem_filter.mpr ⟨hb,ht'⟩⟩
  refine le_trans (Nat.pow_le_pow_left hfg 2)
    (le_trans (sum_mul_sq_le_sq_mul_sq univ f g) (Nat.mul_le_mul ?_ ?_))
  · rw [Fintype.sum_prod_type]
    exact all_rows A S hs
  · rw [Fintype.sum_prod_type,sum_comm]
    exact all_rows B T ht

#print axioms row
#print axioms all_rows
#print axioms edges
end Erdos1107.Cells
