import SpineRise
namespace E68.Spine
open E68.Coupled Finset Polynomial Matrix
noncomputable section
set_option maxHeartbeats 1800000
variable {K : ℕ} {W : Vec K → Prop} {P : Vec K}

theorem Stable.each (h : Stable K W) (hp : W P) (hn : P ≠ 0) (i : Fin K) :
    ∃ Q, W Q ∧ (Q (slot i)).coeff 0 ≠ 0 := by
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero => exact h.first hp hn hi
  | succ i ih =>
    obtain ⟨Q,hQ,hh⟩ := ih (by omega)
    exact h.rise hQ hh hi

theorem Stable.basis (h : Stable K W) (hp : W P) (hn : P ≠ 0) :
    ∃ U : Fin K → Vec K, (∀ i, W (U i)) ∧ (cut U slot).det ≠ 0 := by
  have ht : ∀ i : Fin K, ∃ Q, W Q ∧ (Q (slot i)).coeff 0 ≠ 0 ∧
      ∀ j, j ≠ slot i → (Q j).coeff 0=0 := by
    intro i
    obtain ⟨Q,hQ,hh⟩ := h.each hp hn i
    exact h.pick hQ hh
  choose U hU h₁ h₂ using ht
  have he : (constantCoeff (R:=ℚ)).mapMatrix (cut U slot) =
      Matrix.diagonal (fun i => (U i (slot i)).coeff 0) := by
    ext i j : 1
    change (U i (slot j)).coeff 0 = _
    rw [diagonal_apply]
    split
    · subst j;rfl
    · rename_i hne
      exact h₂ _ _ (fun eq => hne (Fin.ext (congrArg pos eq.symm)))
  refine ⟨U,hU,fun hz => ?_⟩
  have hx := congrArg (constantCoeff (R:=ℚ)) hz
  rw [RingHom.map_det,he,det_diagonal,map_zero] at hx
  exact (prod_ne_zero_iff.mpr (fun i _ => h₁ i)) hx

theorem Stable.sum {α : Type} (h : Stable K W) (hp : W P) (s : Finset α)
    {U : α → Vec K} (hu : ∀ i, W (U i)) : W (∑ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.scale 0 hp
  | @insert i s hi ih => rw [sum_insert hi];exact h.add (hu i) ih

theorem Stable.irreducible (h : Stable K W) (hp : W P) (hn : P ≠ 0) (hk : 0<K)
    (Q : Vec K) (hq : ∀ i, height i ≠ K → Q i=0) : W Q := by
  obtain ⟨U,hU,hu⟩ := h.basis hp hn
  have hg : good U slot Q := by
    intro a
    by_cases ha : height a=K
    · let j : Fin K := ⟨pos a,(pos_lt a (ha.trans_ne hk.ne')).trans_eq ha⟩
      have he : a=slot j := key_eq ha rfl
      apply det_zero_of_column_eq (show (0:Fin (K+1)) ≠ j.succ from (Fin.succ_ne_zero _).symm)
      intro i
      simp [aug,cut,he]
    · apply det_eq_zero_of_column_eq_zero (0:Fin (K+1))
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [aug,cut] using hq a ha
      · simpa [aug,cut] using h.shut (hU j) a ha
  obtain ⟨c,hc⟩ := hg.clear
  apply h.sat hu
  rw [hc]
  exact h.sum hp univ (fun i => h.scale _ (hU i))

end
#print axioms Stable.each
#print axioms Stable.basis
#print axioms Stable.irreducible
end E68.Spine
