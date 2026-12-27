import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! AJ：非满比值集的单位步与注入。 -/
namespace Erdos1107.Pivot
open Finset
variable {q : ℕ} [NeZero q]

theorem step {Z : Finset (ZMod q)} (hne : Z.Nonempty) (hmiss : Z ≠ univ)
    {u : ZMod q} (hu : IsUnit u) : ∃ t∈Z, t+u∉Z := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨v,hv⟩ := hu.exists_left_inv
  by_contra! h
  have hit (n : ℕ) : x+(n:ZMod q)*u∈Z := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
      exact h _ ih
  apply hmiss
  apply eq_univ_of_forall
  intro y
  have hh := hit ((y-x)*v).val
  rw [ZMod.natCast_zmod_val,mul_assoc,hv,mul_one,add_sub_cancel] at hh
  exact hh

omit [NeZero q] in
/-- y−y' 已在比值定义中合格，真正使用的是分母允许性而不是非零。 -/
theorem injective_card {S V Z W : Finset (ZMod q)} {t d : ZMod q}
    (ht : t ∉ Z) (hd : IsUnit d)
    (hr : ∀ x∈S, ∀ z∈S, ∀ y∈V, ∀ w∈V, y ≠ w → t*(y-w)=x-z → t∈Z)
    (hm : ∀ s∈S, ∀ y∈V, d*s+d*t*y∈W) :
    S.card * V.card ≤ W.card := by
  rw [←card_product]
  apply card_le_card_of_injOn (fun z => d*z.1+d*t*z.2)
  · rintro ⟨x,y⟩ h
    exact hm x (mem_product.mp h).1 y (mem_product.mp h).2
  · rintro ⟨x,y⟩ h ⟨z,w⟩ h' he
    obtain ⟨hx,hy⟩ := mem_product.mp h
    obtain ⟨hz,hw⟩ := mem_product.mp h'
    change d*x+d*t*y = d*z+d*t*w at he
    rw [mul_assoc d t y, mul_assoc d t w,←mul_add,←mul_add,hd.mul_right_inj] at he
    by_cases h0 : y=w
    · subst w
      exact Prod.ext (add_right_cancel he) rfl
    · exfalso
      apply ht
      apply hr z hz x hx y hy w hw h0
      rw [mul_sub]
      exact (sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (t*y),he]))

theorem pivot_missing {Z W : Finset (ZMod q)} (hne : Z.Nonempty)
    (hmiss : Z ≠ univ) {u : ZMod q} (hu : IsUnit u) {a b : ℕ}
    (h : ∀ t∈Z, ∃ (S V : Finset (ZMod q)) (d : ZMod q),
      a≤S.card ∧ b≤V.card ∧ IsUnit d ∧
      (∀ x∈S, ∀ z∈S, ∀ y∈V, ∀ w∈V, y ≠ w → (t+u)*(y-w)=x-z → t+u∈Z) ∧
      ∀ s∈S, ∀ y∈V, d*s+d*(t+u)*y∈W) :
    a*b ≤ W.card := by
  obtain ⟨t,ht,h0⟩ := step hne hmiss hu
  obtain ⟨S,V,d,hS,hV,hd,hr,hm⟩ := h t ht
  exact (Nat.mul_le_mul hS hV).trans (injective_card h0 hd hr hm)

#print axioms step
#print axioms injective_card
#print axioms pivot_missing
end Erdos1107.Pivot
