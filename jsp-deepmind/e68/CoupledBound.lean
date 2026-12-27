import CoupledPrime
namespace E68.Coupled
open Finset Polynomial Matrix
noncomputable section
set_option maxHeartbeats 1700000

variable {K N L r : ℕ} {P : Row (Key K)}

theorem empty_level (hd : ∀ a, (P a).natDegree ≤ N) (hem : ¬ (live P N).Nonempty)
    (i : Key K) (hi : P i ≠ 0) : height i = 0 := by
  by_contra h
  apply hem
  refine ⟨(i,(P i).natDegree),in_live.mpr ⟨hd i,h,?_⟩⟩
  change (P i).coeff (P i).natDegree ≠ 0
  rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr hi

theorem jet_ne (hd : ∀ a, (P a).natDegree ≤ N) (hn : P ≠ 0) : jet G P ≠ 0 := by
  by_cases hs : (live P N).Nonempty
  · obtain ⟨m,_,hm⟩ := jet_many hd hs 0
    intro he;rw [he,map_zero] at hm;exact hm rfl
  obtain ⟨a,ha⟩ : ∃ a, P a ≠ 0 := by
    by_contra! he
    exact hn (funext he)
  have hk := empty_level hd hs a ha
  have hz (i : Key K) (h : height i = 0) : pos i = 0 :=
    (i.property.resolve_right (fun t => by unfold height at h;omega)).2
  rw [jet,sum_eq_single_of_mem a (mem_univ a)]
  · rw [G,ite_eq_left hk,mul_one]
    exact mt Polynomial.coe_eq_zero_iff.mp ha
  · intro b _ hb
    have hx : P b = 0 := by
      by_contra hn'
      have h := empty_level hd hs b hn'
      exact hb (key_eq (h.trans hk.symm) ((hz _ h).trans (hz _ hk).symm))
    rw [hx,Polynomial.coe_zero,zero_mul]

theorem joint (hd : ∀ a, (P a).natDegree ≤ N) (hn : P ≠ 0)
    (h : quiet (jet G P) L) (hv : cost N r < L) :
    full (bigSys K) P (r+1) :=
  multiplicity (solves_G K) hd (jet_ne hd hn) h hv

theorem full_le_card {ι : Type} [Fintype ι] {S : Sys ι} {Q : Row ι}
    (hf : full S Q r) : r ≤ Fintype.card ι := by
  obtain ⟨J,hJ⟩ := hf
  have hi : Function.Injective J := by
    intro i j he
    by_contra hh
    apply hJ
    apply det_zero_of_column_eq hh
    simp [cut,he]
  simpa using Fintype.card_le_of_injective J hi

theorem joint_bound (hd : ∀ a, (P a).natDegree ≤ N) (hn : P ≠ 0)
    (h : quiet (jet G P) L) :
    L ≤ cost N (Fintype.card (Key K)) := by
  by_contra! he
  have h1 := full_le_card (joint hd hn h he)
  omega

#print axioms jet_ne
#print axioms joint
#print axioms joint_bound
end
end E68.Coupled
