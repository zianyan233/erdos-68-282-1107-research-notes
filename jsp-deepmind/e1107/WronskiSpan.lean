import WronskiFull
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! BR：去掉独立性假设。固定正权与恒和只需保证非常数坐标张成 1。 -/
namespace Erdos1107.Wronski
noncomputable section
open Polynomial Finset
variable {K ι : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι] {r : ℕ}

theorem indexed_many (g : ι → K[X]) (hi : LinearIndependent K g)
    (hd : ∀ i,0<(g i).natDegree) (hr : Fintype.card ι*(Fintype.card ι-1)≤r)
    (hc : ∑ i,g i = 1) (a : K) :
    ∃ t : K, t≠a ∧ ∃ i, 0<(g i).rootMultiplicity t ∧ (g i).rootMultiplicity t<r := by
  have hk : 2≤Fintype.card ι := by
    by_contra! h
    rcases (show Fintype.card ι=0 ∨ Fintype.card ι=1 by omega) with h|h
    · let := Fintype.card_eq_zero_iff.mp h
      simp at hc
    · obtain ⟨x,hx⟩ := Fintype.card_eq_one_iff.mp h
      rw [Fintype.sum_eq_single x (fun y hy => False.elim (hy (hx y)))] at hc
      have hn := hd x
      simp [hc] at hn
  let e := (Fintype.equivFin ι).symm
  have he : (∑ i,(g ∘ e) i).natDegree=0 := by
    rw [show ∑ i,(g ∘ e) i = ∑ i,g i from Equiv.sum_comp e g,hc,natDegree_one]
  obtain ⟨t,ht,i,hi⟩ := two_low (g ∘ e) (hi.comp e e.injective) hk hr he a
  exact ⟨t,ht,e i,hi⟩

theorem span_low (f : ι → K[X]) (hd : ∀ i, 0<(f i).natDegree)
    (hr : Fintype.card ι*(Fintype.card ι-1)≤r)
    (hc : (1:K[X]) ∈ Submodule.span K (Set.range f)) (a : K) :
    ∃ t : K, t≠a ∧ ∃ i, 0<(f i).rootMultiplicity t ∧ (f i).rootMultiplicity t<r := by
  classical
  obtain ⟨κ,e,he,hsp,hi⟩ := exists_linearIndependent' K f
  let : Fintype κ := Fintype.ofInjective e he
  rw [←hsp,Submodule.mem_span_range_iff_exists_fun] at hc
  obtain ⟨c,hs⟩ := hc
  let S := {i : κ // c i≠0}
  let g : S → K[X] := fun i => C (c i.val) * f (e i.val)
  have hg : ∑ i,g i = 1 := by
    have hh := Fintype.sum_subtype_add_sum_subtype (fun i => c i≠0) (fun i => c i • (f ∘ e) i)
    have hz : (∑ i : {j : κ // ¬ c j ≠ 0}, c i.val • (f ∘ e) i.val) = 0 := by
      apply sum_eq_zero
      intro i _
      rw [not_not.mp i.property,zero_smul]
    rw [hs,hz,add_zero] at hh
    simpa only [S,g,Polynomial.smul_eq_C_mul,Function.comp_apply] using hh
  have hlin : LinearIndependent K g := by
    let w : S → Kˣ := fun i => Units.mk0 (c i.val) i.property
    have hh := (hi.comp (fun i : S => i.val) Subtype.val_injective).units_smul w
    have heq : g = w • ((f ∘ e) ∘ (fun i : S => i.val)) := by
      funext i
      simp [g,w,Units.smul_def,Polynomial.smul_eq_C_mul]
    rwa [heq]
  have hle : Fintype.card S ≤ Fintype.card ι :=
    Fintype.card_le_of_injective (fun i : S => e i.val) (he.comp Subtype.val_injective)
  have hgd (i : S) : 0<(g i).natDegree := by
    unfold g
    rw [natDegree_C_mul i.property]
    exact hd _
  obtain ⟨t,ht,i,h⟩ := indexed_many g hlin hgd
    (le_trans (Nat.mul_le_mul hle (Nat.sub_le_sub_right hle _)) hr) hg a
  unfold g at h
  rw [rootMultiplicity_C_mul i.property] at h
  exact ⟨t,ht,e i.val,h⟩

theorem distinct_low (f : ι → K[X]) (hd : ∀ i, 0<(f i).natDegree)
    (hr : Fintype.card ι*(Fintype.card ι-1)≤r)
    (hc : (1:K[X]) ∈ Submodule.span K (Set.range f)) :
    ∃ a b : K, a≠b ∧ (∃ i, 0<(f i).rootMultiplicity a ∧ (f i).rootMultiplicity a<r)
                   ∧ (∃ j, 0<(f j).rootMultiplicity b ∧ (f j).rootMultiplicity b<r) := by
  obtain ⟨a,_,ha⟩ := span_low f hd hr hc 0
  obtain ⟨b,hb,he⟩ := span_low f hd hr hc a
  exact ⟨a,b,hb.symm,ha,he⟩

#print axioms indexed_many
#print axioms span_low
#print axioms distinct_low
end
end Erdos1107.Wronski
