import TorusValue
namespace E68.Torus
open E68.Prism E68.Coupled E68.Sail Polynomial Matrix Finset
noncomputable section
set_option maxHeartbeats 1600000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem row_degree {M : Matrix ι ι Poly} {g : ι → ℕ}
    (hd : ∀ i j, (M i j).natDegree ≤ g i) :
    M.det.natDegree ≤ ∑ i, g i := by
  rw [←Matrix.det_transpose,det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast,zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  exact sum_le_sum (fun i _ => hd i (σ i))

theorem pay {M : Matrix ι ι Poly} {g h : ι → ℕ}
    (hm : M.det ≠ 0)
    (hd : ∀ i j, M i j ≠ 0 → (M i j).natDegree+h j ≤ g i) :
    M.det.natDegree + ∑ j, h j ≤ ∑ i, g i := by
  let Dm := Matrix.diagonal (fun j => (X:Poly)^(h j))
  have hx : Dm.det = (X:Poly)^(∑ j, h j) := by
    rw [show Dm = Matrix.diagonal _ from rfl,det_diagonal]
    exact prod_pow_eq_pow_sum _ _ _
  have hp : ∀ i j, ((M*Dm) i j).natDegree ≤ g i := by
    intro i j
    rw [show Dm=Matrix.diagonal _ from rfl,Matrix.mul_diagonal]
    by_cases hz : M i j=0
    · simp [hz]
    · rw [natDegree_mul hz (pow_ne_zero _ X_ne_zero),natDegree_X_pow]
      exact hd i j hz
  have hr := row_degree hp
  rw [det_mul,hx,natDegree_mul hm (pow_ne_zero _ X_ne_zero),natDegree_X_pow] at hr
  exact hr

theorem det_quiet {M : Matrix ι ι Series} {l : ι → ℕ}
    (hq : ∀ i j, z^(l j) ∣ M i j) : z^(∑ j, l j) ∣ M.det := by
  classical
  choose r hr using hq
  have he : M = (Matrix.of r) * Matrix.diagonal (fun j => z^(l j)) := by
    ext i j : 1
    rw [Matrix.mul_diagonal,Matrix.of_apply,mul_comm]
    exact hr i j
  rw [he,det_mul,det_diagonal,prod_pow_eq_pow_sum]
  exact dvd_mul_left _ _

theorem volume {M : Matrix ι ι Poly} {B : Matrix ι ι Series} {g h l : ι → ℕ}
    (hm : M.det ≠ 0) (hd : ∀ i j, M i j ≠ 0 → (M i j).natDegree+h j ≤ g i)
    (hb : ∃ v ≤ ∑ j, h j, cf v B.det ≠ 0)
    (hq : ∀ i j, z^(l j) ∣ ((M.map incl)*B) i j) :
    ∑ j, l j ≤ ∑ i, g i := by
  obtain ⟨v,hv,h⟩ := hb
  have he := det_quiet hq
  rw [det_mul,show (M.map incl).det = incl M.det from (incl.map_det M).symm,incl,coeToPowerSeries.ringHom_apply,
    PowerSeries.X_pow_dvd_iff] at he
  have h₁ := PowerSeries.nat_le_order _ _ he
  have h₂ : cf M.det.natDegree (M.det:Series) ≠ 0 := by
    rw [cf,Polynomial.coeff_coe,coeff_natDegree];exact leadingCoeff_ne_zero.mpr hm
  rw [PowerSeries.order_mul] at h₁
  have h₃ := h₁.trans (add_le_add (PowerSeries.order_le _ h₂) (PowerSeries.order_le _ h))
  have h₄ : ∑ j, l j ≤ M.det.natDegree+v := by exact_mod_cast h₃
  exact h₄.trans ((Nat.add_le_add_left hv _).trans (pay hm hd))

theorem factor_cost {M : Matrix ι ι Poly} {B : Matrix ι ι Series} {h : ι → ℕ}
    {r L : ℕ} (J : Finset ι)
    (hm : M.det ≠ 0)
    (hd : ∀ i j, M i j ≠ 0 → (M i j).natDegree+h j ≤ r + Fintype.card ι)
    (hb : ∃ v ≤ ∑ j, h j, cf v B.det ≠ 0)
    (hq : ∀ i j, j∈J → z^L ∣ ((M.map incl)*B) i j) :
    J.card*L ≤ Fintype.card ι * (r + Fintype.card ι) := by
  have hh : ∀ i j, z^(if j∈J then L else 0) ∣ ((M.map incl)*B) i j := by
    intro i j;split
    · exact hq _ _ (by assumption)
    · simp
  have he := volume (l:=fun j => if j∈J then L else 0)
    (g:=fun _ => r+Fintype.card ι) hm hd hb hh
  simpa [←sum_filter] using he
end
#print axioms pay
#print axioms volume
#print axioms factor_cost
end E68.Torus
