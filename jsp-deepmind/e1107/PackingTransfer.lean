import Local
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
/-! AM：有界装箱数与原 r+1 项漏集导出中间项数的精确计数。 -/
namespace Erdos1107.Packing
open Finset

def More (r k n : ℕ) : Prop :=
  ∃ s : List ℕ, s.length ≤ (r+1)+k ∧ (∀ x ∈ s, Nat.Full r x) ∧ s.sum = n

theorem first (r n : ℕ) : More r 0 n ↔ SumOfRPowerful r n := Iff.rfl

theorem lift {r k n : ℕ} {t : List ℕ} (hl : t.length ≤ k)
    (hf : ∀ y ∈ t, Nat.Full r y) (hn : t.sum ≤ n)
    (hr : SumOfRPowerful r (n-t.sum)) : More r k n := by
  obtain ⟨s,hs,he,hg⟩ := hr
  refine ⟨s ++ t, by rw [List.length_append]; exact Nat.add_le_add hs hl, ?_, ?_⟩
  · intro y hy
    exact (List.mem_append.mp hy).elim (he y) (hf y)
  · rw [List.sum_append,hg,Nat.sub_add_cancel hn]

variable {ι : Type*}
def overlap (A : Finset ι) (B : Finset ℕ) (t : ι → List ℕ) (m : ℕ) :=
  (A.filter fun i => m+(t i).sum ∈ B).card

/-- 即使多个指标给同一尾和，计数仍然有效，重数全部算进 overlap。 -/
theorem double_count (A : Finset ι) (B E : Finset ℕ) (t : ι → List ℕ)
    {K : ℕ} (bound : ∀ m ∈ E, overlap A B t m ≤ K) :
    (∑ n ∈ B, (A.filter fun i => (t i).sum ≤ n ∧ n-(t i).sum ∈ E).card)
      ≤ E.card * K := by
  have eq (n : ℕ) : (A.filter fun i => (t i).sum ≤ n ∧ n-(t i).sum ∈ E).card =
      ∑ m ∈ E, (A.filter fun i => m+(t i).sum = n).card := by
    let S := A.filter fun i => (t i).sum ≤ n ∧ n-(t i).sum ∈ E
    have h : Set.MapsTo (fun i => n-(t i).sum) (↑S : Set ι) ↑E :=
      fun _ hi => (mem_filter.mp hi).2.2
    refine (card_eq_sum_card_fiberwise h).trans ?_
    apply sum_congr rfl
    intro m hm
    congr 1
    ext i
    simp only [S, mem_filter]
    constructor
    · rintro ⟨⟨hi,hle,_⟩,he⟩
      exact ⟨hi, by omega⟩
    · rintro ⟨hi,he⟩
      have hs : n-(t i).sum=m := by omega
      exact ⟨⟨hi, by omega, by rwa [hs]⟩,hs⟩
  simp_rw [eq]
  rw [sum_comm]
  calc
    _ = ∑ m ∈ E, overlap A B t m := by
      refine sum_congr rfl (fun m _ => ?_)
      exact sum_card_fiberwise_eq_card_filter A B (fun i => m+(t i).sum)
    _ ≤ ∑ _m ∈ E, K := sum_le_sum bound
    _ = _ := by simp

theorem transfer {r k K : ℕ} {A : Finset ι} {B E : Finset ℕ} {t : ι → List ℕ}
    (hl : ∀ i ∈ A, (t i).length ≤ k)
    (hf : ∀ i ∈ A, ∀ y ∈ t i, Nat.Full r y)
    (hn : ∀ n ∈ B, ∀ i ∈ A, (t i).sum ≤ n)
    (exc : ∀ n ∈ B, ¬ More r k n)
    (cover : ∀ n ∈ B, ∀ i ∈ A, ¬ SumOfRPowerful r (n-(t i).sum) → n-(t i).sum ∈ E)
    (bound : ∀ m ∈ E, overlap A B t m ≤ K) :
    B.card * A.card ≤ E.card * K := by
  refine le_trans ?_ (double_count A B E t bound)
  rw [← Nat.nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro n h
  apply card_le_card
  intro i hi
  have hni := hn n h i hi
  exact mem_filter.mpr ⟨hi,hni,cover n h i hi
    (fun hy => exc n h (lift (hl i hi) (hf i hi) hni hy))⟩

#print axioms first
#print axioms lift
#print axioms double_count
#print axioms transfer
end Erdos1107.Packing
