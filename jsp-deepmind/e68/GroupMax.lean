import GroupFit
namespace E68.Grouped
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 920000
variable {K ι : Type*} [Field K] [DecidableEq ι]
variable {s : Size K} {t : Finset ι} {z : ι → K} {i j : ι} {P : K → K} {M : ℝ}

structure Cut (s : Size K) (P : K → K) (M : ℝ) (r : ℕ) where
  low : K[X]
  deg : low.degree < r
  big : ∃ b, M ≤ s.w (low.coeff b)
  rest : ∀ x : K, s.w x < 1 → s.w (P x-low.eval x) ≤ M * s.w x ^ r

theorem peak (h : Clean s t z) (hm : 0 < M) (c : Cut s P M #t) :
    ∃ i ∈ t, M * s.w (pivot z t i) ≤ s.w (P (z i)) ∧
      ∀ y, (∀ j ∈ t, s.w y < s.w (z j)) → s.w (P y) ≤ s.w (P (z i)) := by
  obtain ⟨b,hb⟩ := c.big
  obtain ⟨i,hi,h1,h2⟩ := fit_max h c.deg hm hb
  rw [span,s.quo (h.sp_pos hi),le_div_iff₀ (h.sp_pos hi)] at h1
  have hs := h.hi i hi
  have h3 : M * s.w (z i) ^ #t < s.w (c.low.eval (z i)) := by
    apply lt_of_lt_of_le _ h1
    apply mul_lt_mul_of_pos_left _ hm
    have hc := card_pos.mpr (show t.Nonempty from ⟨i,hi⟩)
    apply lt_of_lt_of_le _ (h.sp_lo hi)
    exact pow_lt_pow_right_of_lt_one₀ (h.lo i hi) hs (by omega)
  have h4 : s.w (P (z i)) = s.w (c.low.eval (z i)) := by
    have he := s.lead (lt_of_le_of_lt (c.rest _ hs) h3)
    rw [show c.low.eval (z i)+(P (z i)-c.low.eval (z i))=P (z i) by ring] at he
    exact he
  refine ⟨i,hi,h1.trans h4.ge,?_⟩
  intro y hy
  have hy' := hy i hi
  rw [h4]
  conv_lhs => rw [show P y=c.low.eval y+(P y-c.low.eval y) by ring]
  apply (s.add _ _).trans
  exact max_le (fit_tail h c.deg hi h2 hy) ((c.rest _ (hy'.trans hs)).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (s.nonneg _) hy'.le _) hm.le).trans h3.le))

#print axioms peak
end
end E68.Grouped
