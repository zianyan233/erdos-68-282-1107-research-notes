import ShortPairs
/-! BS：两个因子都不小时，仅用单类绝对上界和失配直径。 -/
namespace Erdos1107.Short
noncomputable section
open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction
variable {G : Type*} [Group G] [Fintype G]

theorem middle (S : Finset (ℕ × ℕ)) {R : ℕ} {c : ℕ → G} {g : G}
    {X Y Z T A B : ℝ} (hY : 0 < Y) (hXY : Y ≤ X)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : ∀ u v, good R u → good R v → c (u*v) = c u*c v)
    (hne : ¬ short R c g Y)
    (hS : ∀ p ∈ S, hit R c g X p.1 p.2 ∧ Z ≤ (p.1:ℝ) ∧ T ≤ X/(p.1:ℝ))
    (hw : cap R c (fun u => Λ u) Z X A)
    (hv : cap R c (fun _ => 1) T X B) :
    (∑ p ∈ S, Λ p.1) ≤ (Fintype.card G:ℝ) *
      ((B*X)*(A*(1+(Real.log X-Real.log Y)))) := by
  have hX := hY.le.trans hXY
  let f : ℕ × ℕ → G := fun p => c p.1
  rw [←sum_fiberwise S f]
  rw [←nsmul_eq_mul,←card_univ,←sum_const]
  refine sum_le_sum fun h _ => ?_
  let F := S.filter fun p => f p = h
  let U := F.image Prod.fst
  have hF : ∀ p ∈ F, hit R c g X p.1 p.2 ∧ T ≤ X/(p.1:ℝ) := by
    intro p hp
    have h' := hS p (mem_filter.mp hp).1
    exact ⟨h'.1,h'.2.2⟩
  have hU : ∀ u ∈ U, good R u ∧ c u = h ∧ Z ≤ (u:ℝ) ∧ (u:ℝ) ≤ X := by
    intro u hu
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    have h' := hS p (mem_filter.mp hp).1
    have h1 : (1:ℝ) ≤ p.2 := by exact_mod_cast h'.1.2.1.1
    exact ⟨h'.1.1,(mem_filter.mp hp).2,h'.2.1,
      (le_mul_of_one_le_right (Nat.cast_nonneg p.1) h1).trans h'.1.2.2.2⟩
  have hD : ∀ a ∈ U, ∀ b ∈ U, Real.log b - Real.log a ≤ Real.log X - Real.log Y := by
    intro a ha b hb
    have e := (hU a ha).2.1.trans (hU b hb).2.1.symm
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hb
    exact diameter hY hc hne (hU a ha).1 e (hF p hp).1
  have hm : ∀ u ∈ U, (∑ t ∈ U with t ≤ u, Λ t) ≤ A*(u:ℝ) := by
    intro u hu
    apply hw h _ (hU u hu).2.2.1 (hU u hu).2.2.2
    intro v hv'
    obtain ⟨hv0,hle⟩ := mem_filter.mp hv'
    exact ⟨(hU v hv0).1,(hU v hv0).2.1,Nat.cast_le.mpr hle⟩
  have hb := harmonic U (fun u => Λ u) hA (sub_nonneg.mpr (Real.log_le_log hY hXY))
    (fun u hu => (hU u hu).1.1) hD hm
  have hp := fibres F Prod.fst Prod.snd (fun _ _ => Prod.ext)
    hX (fun u => Λ u) _ (fun _ => vonMangoldt_nonneg) hF hv
  simp only [mul_one] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left hb (mul_nonneg hB hX))

#print axioms middle
end
end Erdos1107.Short
