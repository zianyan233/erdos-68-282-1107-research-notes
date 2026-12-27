import PivotEnergy

/-! AJ：全部方向合计，不要求列在模 p 上不重复。 -/
namespace Erdos1107.Pivot
open Finset
open scoped Classical
variable {q : ℕ} [NeZero q]

lemma cross_col (x y w : ZMod q) (S : Finset (ZMod q)) :
    (∑ t : ZMod q, ∑ z∈S, if z+t*w=x+t*y then (1:ℕ) else 0)
      ≤ S.card + (if IsUnit (y-w) then 0 else q) := by
  by_cases h : IsUnit (y-w)
  · simp only [h,↓reduceIte,add_zero]; rw [Finset.sum_comm]
    apply le_trans (sum_le_card_nsmul _ _ 1 _)
    · simp
    intro z _
    rw [sum_boole]
    simp only [Nat.cast_id]
    apply card_le_one.mpr
    intro a ha b hb
    have ea : z+a*w=x+a*y := (mem_filter.mp ha).2
    have eb : z+b*w=x+b*y := (mem_filter.mp hb).2
    apply h.mul_left_inj.mp
    have e (v : ZMod q) (he : z+v*w=x+v*y) : v*(y-w)=z-x := by
      rw [mul_sub]
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (v*y),←he])
    exact (e a ea).trans (e b eb).symm
  · simp only [h,↓reduceIte]
    apply le_trans (sum_le_card_nsmul _ _ 1 _)
    · simp [ZMod.card]
    intro t _
    rw [sum_boole]
    simp only [Nat.cast_id]
    apply card_le_one.mpr
    intro a ha b hb
    exact add_right_cancel ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

def related (B : Finset (ZMod q)) (y : ZMod q) : ℕ :=
    (B.filter (fun w=> ¬IsUnit (y-w))).card

lemma energy_mean {S B : Finset (ZMod q)} {L : ℕ} (hc : ∀ y∈B, related B y ≤ L) :
    (∑ t : ZMod q, energy (S ×ˢ B) (fun z=>z.1+t*z.2))
      ≤ S.card * B.card * (B.card*S.card+q*L) := by
  unfold energy
  rw [sum_comm, ←card_product]
  apply le_trans (sum_le_card_nsmul _ _ _ _)
  · rw [smul_eq_mul,card_product]
  rintro ⟨x,y⟩ h
  have h0 := hc y (mem_product.mp h).2
  have e (t : ZMod q) :
      (∑ z∈S ×ˢ B, if z.1+t*z.2=x+t*y then (1:ℕ) else 0) =
         ∑ w∈B, ∑ z∈S, if z+t*w=x+t*y then 1 else 0 := by
    rw [sum_product,sum_comm]
  change (∑ t : ZMod q, ∑ z∈S ×ˢ B, if z.1+t*z.2=x+t*y then (1:ℕ) else 0) ≤ _
  simp_rw [e]
  rw [sum_comm]
  apply le_trans (sum_le_sum (fun w _ => cross_col x y w S))
  rw [sum_add_distrib,sum_const,smul_eq_mul]
  apply Nat.add_le_add_left
  calc
    _ = ∑ w∈B, q*(if ¬IsUnit (y-w) then (1:ℕ) else 0) := by
      apply sum_congr rfl
      intro w _
      by_cases hw : IsUnit (y-w) <;> simp [hw]
    _ = q * related B y := by rw [← mul_sum,sum_boole]; rfl
    _ ≤ q*L := Nat.mul_le_mul_left _ h0

theorem pivot_full {S B W : Finset (ZMod q)} {L a b : ℕ} (hc : ∀ y∈B, related B y ≤ L)
    (hv : ∀ t : ZMod q, ∃ (U V : Finset (ZMod q)) (d : ZMod q),
      U ⊆ S ∧ V ⊆ B ∧ a≤U.card ∧ b≤V.card ∧ IsUnit d ∧
      ∀ x∈U, ∀ y∈V, d*x+d*t*y∈W) :
    q*(a*b)^2 ≤ W.card * (S.card * B.card * (B.card*S.card+q*L)) := by
  apply le_trans _ (Nat.mul_le_mul_left _ (energy_mean (S:=S) hc))
  have hsum : q*(a*b)^2 = ∑ _t : ZMod q, (a*b)^2 := by
    rw [sum_const,card_univ,ZMod.card,smul_eq_mul]
  rw [mul_sum, hsum]
  apply sum_le_sum
  intro t _
  obtain ⟨U,V,d,hU,hV,ha,hb,hd,hm⟩ := hv t
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul ha hb) _).trans ((scaled_image hd hm).trans
    (Nat.mul_le_mul_left _ (energy_mono (Finset.product_subset_product hU hV) _)))

#print axioms cross_col
#print axioms energy_mean
#print axioms pivot_full
end Erdos1107.Pivot
