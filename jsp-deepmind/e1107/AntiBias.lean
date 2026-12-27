import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-! BF：局部偏多类的补集平均，及允许无限多行的统一选点。 -/
noncomputable section
namespace Erdos1107.Bias
open Finset

section Local
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem complement (E : Finset α) (f : α → ℝ) {l u : ℝ}
    (ht : ∑ a, f a ≤ (Fintype.card α:ℝ))
    (hE : ∀ a ∈ E, l≤f a)
    (h : (Fintype.card α:ℝ) ≤ E.card*l+Eᶜ.card*u) :
    ∑ a ∈ Eᶜ, f a ≤ Eᶜ.card*u := by
  rw [← sum_add_sum_compl E] at ht
  have hu : E.card*l ≤ ∑ a ∈ E, f a := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hE
  linarith

lemma card_add (E : Finset α) : (E.card:ℝ)+Eᶜ.card=Fintype.card α := by
  have h : E.card+Eᶜ.card=Fintype.card α := by
    rw [card_compl]
    have := card_le_univ E
    omega
  exact_mod_cast h

theorem deficit (E : Finset α) (f : α → ℝ) {δ c : ℝ} (hd : 0≤δ) (hc : 0≤c)
    (ht : ∑ a, f a ≤ (Fintype.card α:ℝ))
    (hE : ∀ a ∈ E, 1+c≤f a)
    (he : δ*Fintype.card α≤E.card) :
    ∑ a ∈ Eᶜ, f a ≤ Eᶜ.card*(1-δ*c) := by
  apply complement E f ht hE
  have h := card_add E
  have he' : δ*Eᶜ.card ≤ E.card :=
    le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_univ Eᶜ) hd) he
  nlinarith only [h,mul_le_mul_of_nonneg_right he' hc]

theorem residual (E : Finset α) (f : α → ℝ) {c : ℝ} (hc : 0≤c)
    (ht : ∑ a, f a ≤ (Fintype.card α:ℝ))
    (hE : ∀ a ∈ E, 1-c≤f a)
    (he : E.card≤Eᶜ.card) :
    ∑ a ∈ Eᶜ, f a ≤ Eᶜ.card*(1+c) := by
  apply complement E f ht hE
  have h : (E.card:ℝ) ≤ Eᶜ.card := by exact_mod_cast he
  nlinarith only [card_add E,mul_le_mul_of_nonneg_right h hc]

theorem wild (E : Finset α) (f : α → ℝ) (hf : ∀ a, 0≤f a)
    (ht : ∑ a, f a ≤ (Fintype.card α:ℝ))
    (he : E.card≤Eᶜ.card) :
    ∑ a ∈ Eᶜ, f a ≤ Eᶜ.card*2 := by
  apply complement E f ht (l:=0) (fun a _ => hf a)
  have h : (E.card:ℝ) ≤ Eᶜ.card := by exact_mod_cast he
  linarith only [card_add E,h]

theorem local_mass {β : Type*} (S : Finset β) (g : β → α) (d : ℝ)
    (h : d*S.card ≤ Fintype.card α) :
    ∑ a, d*((S.filter fun y => g y=a).card:ℝ) ≤ Fintype.card α := by
  rw [← mul_sum,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
  simpa using h
end Local

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    (A : ∀ i, Finset (κ i)) (w : R → ℝ) (f : R → ∀ i, κ i → ℝ) (u : R → ι → ℝ)

theorem packet (r : R)
    (hf : ∀ i, ∀ a ∈ A i, 0≤f r i a)
    (hu : ∀ i, ∑ a ∈ A i, f r i a ≤ (A i).card*u r i) :
    ∑ x ∈ Fintype.piFinset A, ∏ i, f r i (x i) ≤
      (Fintype.piFinset A).card * ∏ i, u r i := by
  rw [← prod_univ_sum, Fintype.card_piFinset, Nat.cast_prod,← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => sum_nonneg (hf i)) (fun i _ => hu i)

theorem finite_choice (S : Finset R) (hA : ∀ i, (A i).Nonempty)
    (hw : ∀ r, 0≤w r) (hf : ∀ r i, ∀ a ∈ A i, 0≤f r i a)
    (hu : ∀ r i, ∑ a ∈ A i, f r i a ≤ (A i).card*u r i) :
    ∃ x ∈ Fintype.piFinset A, ∑ r ∈ S, w r*(∏ i, f r i (x i)) ≤ ∑ r ∈ S, w r*(∏ i, u r i) := by
  apply exists_le_of_sum_le (Fintype.piFinset_nonempty.mpr hA)
  rw [sum_comm,sum_const,nsmul_eq_mul,mul_sum]
  apply sum_le_sum
  intro r _
  rw [← mul_sum,mul_left_comm _ (w r)]
  exact mul_le_mul_of_nonneg_left (packet A f u r (hf r) (hu r)) (hw r)

/-- R 可以是无限核表；不以不同截断选取不同剩余类。 -/
theorem simultaneous (hA : ∀ i, (A i).Nonempty)
    (hw : ∀ r, 0≤w r) (hf : ∀ r i, ∀ a ∈ A i, 0≤f r i a)
    (hu : ∀ r i, ∑ a ∈ A i, f r i a ≤ (A i).card*u r i)
    (B : ℝ) (hb : ∀ S : Finset R, ∑ r ∈ S, w r*(∏ i, u r i) ≤ B) :
    ∃ x ∈ Fintype.piFinset A, ∀ S : Finset R, ∑ r ∈ S, w r*(∏ i, f r i (x i)) ≤ B := by
  classical
  by_contra! h
  let T := Fintype.piFinset A
  have h' (x : ∀ i, κ i) : ∃ S : Finset R, x ∈ T →
      B < ∑ r ∈ S, w r*(∏ i, f r i (x i)) := by
    by_cases hx : x ∈ T
    · obtain ⟨s,hs⟩ := h x hx
      exact ⟨s,fun _ => hs⟩
    · exact ⟨∅,fun e => False.elim (hx e)⟩
  choose S hs using h'
  let U := T.biUnion S
  obtain ⟨x,hx,he⟩ := finite_choice A w f u U hA hw hf hu
  have hsub : S x ⊆ U := fun _ hr => mem_biUnion.mpr ⟨x,hx,hr⟩
  apply not_lt_of_ge (he.trans (hb U))
  apply lt_of_lt_of_le (hs x hx)
  apply sum_le_sum_of_subset_of_nonneg hsub
  intro r _ _
  exact mul_nonneg (hw r) (prod_nonneg (fun i _ => hf r i _ (Fintype.mem_piFinset.mp hx i)))

#print axioms deficit
#print axioms residual
#print axioms wild
#print axioms local_mass
#print axioms packet
#print axioms finite_choice
#print axioms simultaneous
end Erdos1107.Bias
