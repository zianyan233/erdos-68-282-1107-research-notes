import GroupGrid

namespace E68.Grouped
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 920000
variable {K ι : Type*} [Field K] [DecidableEq ι]
variable {s : Size K} {t : Finset ι} {z : ι → K} {i j : ι}

theorem interp (h : Clean s t z) {f : K[X]} (hf : f.degree < #t) :
    f = ∑ j ∈ t, C (f.eval (z j)/pivot z t j) * grid z (t.erase j) := by
  conv_lhs => rw [Lagrange.eq_interpolate h.inj hf,Lagrange.interpolate_apply]
  apply sum_congr rfl
  intro j _
  rw [Lagrange.basis]
  simp only [Lagrange.basisDivisor]
  rw [prod_mul_distrib, ←map_prod, prod_inv_distrib]
  rw [pivot,grid_eval,div_eq_mul_inv,map_mul,mul_assoc]
  rfl

omit [DecidableEq ι] in
theorem grid_y (s : Size K) {y : K} (hy : ∀ j ∈ t, s.w y < s.w (z j)) :
    s.w ((grid z t).eval y) ≤ vol s z t := by
  rw [grid_eval,s.prod,vol]
  exact prod_le_prod₀ (fun _ _ => s.nonneg _)
    (fun i hi => (s.sub _ _).trans (max_le (hy _ hi).le le_rfl))

def span (s : Size K) (z : ι → K) (t : Finset ι) (f : K[X]) (j : ι) :=
  s.w (f.eval (z j)/pivot z t j)

theorem fit_max (h : Clean s t z) {f : K[X]} (hf : f.degree < #t)
    {u : ℝ} (hu : 0 < u) {b : ℕ} (hb : u ≤ s.w (f.coeff b)) :
    ∃ i ∈ t, u ≤ span s z t f i ∧ ∀ j ∈ t, span s z t f j ≤ span s z t f i := by
  have h1 : ∃ j ∈ t, u ≤ span s z t f j := by
    by_contra! hh
    apply (not_lt.mpr hb)
    conv_lhs => rw [interp h hf,finsetSum_coeff]
    apply s.sum_lt hu
    intro i hi
    rw [coeff_C_mul,s.mul]
    have hg := grid_coeff s (t:=t.erase i) (z:=z)
      (fun j hj => (h.hi _ (mem_erase.mp hj).2).le) b
    exact lt_of_le_of_lt (mul_le_of_le_one_right (s.nonneg _) hg) (hh i hi)
  obtain ⟨j,hj,hju⟩ := h1
  obtain ⟨i,hi,hmax⟩ := t.exists_max_image (span s z t f) ⟨j,hj⟩
  exact ⟨i,hi,hju.trans (hmax j hj),hmax⟩

theorem fit_tail (h : Clean s t z) {f : K[X]} (hf : f.degree < #t)
    (hi : i ∈ t) (hm : ∀ j ∈ t, span s z t f j ≤ span s z t f i)
    {y : K} (hy : ∀ j ∈ t, s.w y < s.w (z j)) :
    s.w (f.eval y) ≤ s.w (f.eval (z i)) := by
  conv_lhs => rw [interp h hf, eval_finsetSum]
  apply s.sum_le (s.nonneg _)
  intro j hj
  rw [eval_mul,eval_C,s.mul]
  have h1 := grid_y s (t:=t.erase j) (z:=z) (fun _ hk => hy _ (mem_erase.mp hk).2)
  apply le_trans (mul_le_mul (hm j hj) (h1.trans (h.volume hi hj))
    (s.nonneg _) (s.nonneg _))
  rw [span,s.quo (h.sp_pos hi),div_mul_cancel₀ _ (h.sp_pos hi).ne']

#print axioms fit_max
#print axioms fit_tail
end
end E68.Grouped
