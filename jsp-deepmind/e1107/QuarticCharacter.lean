import EulerTrap

/-! 避开有限表的四次平方值：常数倍平方例外不可删。 -/
namespace Erdos1107.CharacterJet
open Polynomial Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "k" => ZMod p

theorem quartic_square (q : k[X]) (hq : q.natDegree=4)
    (hn : ∀ c : k, c ≠ 0 → ∀ w : k[X], q ≠ C c * w^2)
    (s : Finset k) (hs : 4*s.card+6 < p) :
    ∃ x : k, x ∉ s ∧ IsSquare (q.eval x) := by
  let g : k[X] := ∏ b ∈ s, (X-C b)
  have hg : g ≠ 0 :=
    (monic_prod_of_monic s _ (fun i _ => monic_X_sub_C i)).ne_zero
  have hgd : g.natDegree = s.card := by
    unfold g
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C i)]
    simp
  have hF : ringChar k ≠ 2 := by rw [ringChar.eq k p]; omega
  by_contra! h
  have h0 : ∀ x : k, (g*(q^(p/2)+1)).eval x = 0 := by
    intro x
    rw [eval_mul,eval_add,eval_pow,eval_one]
    by_cases he : x ∈ s
    · apply mul_eq_zero_of_left
      unfold g
      rw [eval_prod]
      exact Finset.prod_eq_zero he (by simp)
    have hx : q.eval x ≠ 0 := fun he0 => h x he (by simp [he0])
    have hn1 := (FiniteField.pow_dichotomy hF hx).resolve_left
      (mt (FiniteField.isSquare_iff hF hx).mpr (h x he))
    rw [ZMod.card] at hn1
    rw [hn1,neg_add_cancel,mul_zero]
  obtain ⟨c,hc,w,hw⟩ := square_of_rare hq hg (by omega) h0
  exact hn c hc w hw

theorem many_squares (q : k[X]) (hq : q.natDegree=4)
    (hn : ∀ c : k, c ≠ 0 → ∀ w : k[X], q ≠ C c * w^2)
    (s : Finset k) (hs : ∀ x : k, q.eval x ≠ 0 → IsSquare (q.eval x) → x ∈ s) :
    p ≤ 4*s.card+22 := by
  classical
  by_contra! hb
  have hq0 : q ≠ 0 := fun h => by simp [h] at hq
  have h1 := q.roots.toFinset_card_le
  have h2 := Polynomial.card_roots' q
  have h3 := card_union_le s q.roots.toFinset
  obtain ⟨x,hx,hsq⟩ := quartic_square q hq hn (s ∪ q.roots.toFinset) (by omega)
  rw [mem_union,Multiset.mem_toFinset,mem_roots hq0] at hx
  exact hx (or_iff_not_imp_right.mpr fun h => hs x h hsq)

#print axioms quartic_square
#print axioms many_squares
end
end Erdos1107.CharacterJet
