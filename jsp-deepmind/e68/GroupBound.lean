import GroupRows

namespace E68.Grouped
open Finset Polynomial
noncomputable section
set_option maxHeartbeats 1020000
variable {K ι : Type*} [Field K] [DecidableEq ι]
variable {s : Size K} {t u : Finset ι} {z c : ι → K} {i j : ι} {P : K → K} {M : ℝ}

/-- 任取 t 中 j 去掉一次半径。-/
theorem bound (h : Clean s t z) (hj : j ∈ t) (hu : t ⊆ u)
    (hs : ∀ k ∈ u, k ∉ t → ∀ i ∈ t, s.w (z k) < s.w (z i))
    (hc : ∀ i ∈ u, s.w (c i) = 1)
    (hm : 0 < M) (cut : Cut s P M #t) :
    ∃ k < #t, M * vol s z t * vol s z (t.erase j) ≤ s.w (moment u z c P k) := by
  obtain ⟨i,hi,hp,ht⟩ := peak h hm cut
  have hp' := lt_of_lt_of_le (mul_pos hm (h.sp_pos hi)) hp
  have he := row_size hi h hu hs hc hp' ht
  have hv := (h.mono (erase_subset j _)).prodpos
  have hb := mul_pos (mul_pos hm h.prodpos) hv
  by_contra! hh
  have hw := roll_pick hi h c P hb hh
  rw [he] at hw
  apply (not_le.mpr hw)
  apply mul_le_mul _ (h.volume hi hj) hv.le (mul_nonneg hp'.le (s.nonneg _))
  calc
    _ ≤ M * (s.w (z i) * s.w (pivot z t i)) :=
      mul_le_mul_of_nonneg_left (h.vol_le hi) hm.le
    _ = M * s.w (pivot z t i) * s.w (z i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hp (s.nonneg _)

#print axioms bound
end
end E68.Grouped
