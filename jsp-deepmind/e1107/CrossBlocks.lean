import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

/-! BO：每组三选一的坐标平面，以及剩余单项式的完整分组。 -/
namespace Erdos1107.Cross
open Finset
variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
theorem hitting {a b c s : Finset ι}
    (h : ∀ i ∈ a, ∀ j ∈ b, ∀ k ∈ c, i ∈ s ∨ j ∈ s ∨ k ∈ s) :
    a ⊆ s ∨ b ⊆ s ∨ c ⊆ s := by
  by_cases ha : a ⊆ s
  · exact .inl ha
  by_cases hb : b ⊆ s
  · exact .inr (.inl hb)
  obtain ⟨i,hi,he⟩ := not_subset.mp ha
  obtain ⟨j,hj,hf⟩ := not_subset.mp hb
  exact .inr (.inr (fun k hk => ((h i hi j hj k hk).resolve_left he).resolve_left hf))

omit [DecidableEq ι] in
theorem propagate {a b c : Finset ι} {P : ι → ι → ι → Prop}
    {x y z : ι} (hx : x ∈ a) (hy : y ∈ b) (hz : z ∈ c) (h : P x y z)
    (A : ∀ i ∈ a, ∀ j ∈ b, ∀ k ∈ c, P i j k → ∀ u ∈ a, P u j k)
    (B : ∀ i ∈ a, ∀ j ∈ b, ∀ k ∈ c, P i j k → ∀ v ∈ b, P i v k)
    (C : ∀ i ∈ a, ∀ j ∈ b, ∀ k ∈ c, P i j k → ∀ w ∈ c, P i j w) :
    ∀ i ∈ a, ∀ j ∈ b, ∀ k ∈ c, P i j k :=
  fun i hi j hj k hk => C i hi j hj z hz (B i hi y hy z hz (A x hx y hy z hz h i hi) j hj) k hk

variable [Fintype ι]
theorem exactly {s : Finset ι} {e : ℕ} {u : ι → ℕ} (hs : s.card=e)
    (hu : (∑ i, u i) = e) (h : ∀ i ∈ s, 0 < u i) :
    ∀ i, u i = if i ∈ s then 1 else 0 := by
  let v : ι → ℕ := fun i => if i ∈ s then 1 else 0
  have hv : (∑ i, v i) = e := by
    dsimp only [v]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]; simp [hs]
  have hl (i : ι) : v i ≤ u i := by
    dsimp only [v]
    split
    · exact h i ‹i ∈ s›
    · exact Nat.zero_le _
  intro i
  apply (hl i).antisymm'
  by_contra! hh
  have hlt := sum_lt_sum (fun j (_ : j ∈ univ) => hl j) ⟨i,mem_univ i,hh⟩
  rw [hv,hu] at hlt
  exact (lt_irrefl _) hlt

theorem blocks {a b c : Finset ι} {e : ℕ} {u : ι → ℕ}
    (ha : a.card=e) (hb : b.card=e) (hc : c.card=e) (hu : (∑ i, u i)=e)
    (h : ∀ i ∈ a, ∀ j ∈ b, ∀ k ∈ c, 0 < u i ∨ 0 < u j ∨ 0 < u k) :
    ∃ s ∈ ({a,b,c} : Finset (Finset ι)), ∀ i, u i = if i ∈ s then 1 else 0 := by
  let S := univ.filter (fun i => 0 < u i)
  have he : a ⊆ S ∨ b ⊆ S ∨ c ⊆ S := hitting (by simpa [S] using h)
  rcases he with h'|h'|h'
  · exact ⟨a,by simp,exactly ha hu fun _ hi => (mem_filter.mp (h' hi)).2⟩
  · exact ⟨b,by simp,exactly hb hu fun _ hi => (mem_filter.mp (h' hi)).2⟩
  · exact ⟨c,by simp,exactly hc hu fun _ hi => (mem_filter.mp (h' hi)).2⟩

#print axioms hitting
#print axioms propagate
#print axioms exactly
#print axioms blocks
end Erdos1107.Cross
