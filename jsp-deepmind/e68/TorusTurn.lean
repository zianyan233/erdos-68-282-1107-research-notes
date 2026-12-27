import TorusScale
import Mathlib.LinearAlgebra.Matrix.Polynomial
namespace E68.Torus
open E68.Prism E68.Coupled E68.Sail Polynomial Matrix Finset
noncomputable section
set_option maxHeartbeats 1800000

def slice (f : Polynomial Series) (t : ℕ) : Poly :=
  ∑ a ∈ f.support, Polynomial.monomial a (cf t (f.coeff a))

theorem slice_at (f : Polynomial Series) (t i : ℕ) :
    (slice f t).coeff i = cf t (f.coeff i) := by
  rw [slice,finsetSum_coeff,sum_eq_single i,coeff_monomial,Finsupp.single_eq_same]
  · intro j _ h
    rw [coeff_monomial];simp [h.symm]
  · intro h
    have he := notMem_support_iff.mp h
    rw [he,map_zero,map_zero,coeff_zero]

theorem slice_eval (f : Polynomial Series) (t : ℕ) (u : ℚ) :
    eval u (slice f t)=cf t (eval (kC u) f) := by
  rw [slice,eval_finsetSum]
  conv_rhs => rw [eval_eq_sum,Polynomial.sum]
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [eval_monomial,←map_pow,cf,PowerSeries.coeff_mul_C]

theorem interp {f : Polynomial Series} {v : ℕ} (he : ∀ u : ℚ, z^v ∣ eval (kC u) f) (i : ℕ) :
    z^v ∣ f.coeff i := by
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro t ht
  have hx : slice f t=0 := by
    apply Polynomial.funext
    intro u
    rw [slice_eval,eval_zero]
    exact PowerSeries.X_pow_dvd_iff.mp (he u) t ht
  rw [show PowerSeries.coeff t (f.coeff i)=(slice f t).coeff i from
    (slice_at f _ _).symm,hx,coeff_zero]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem turn {A B : Matrix ι ι Series} {v : ℕ}
    (hd : ∀ u : ℚ, z^v ∣ ((kC u) • A+B).det) : z^v ∣ A.det := by
  rw [←coeff_det_X_add_C_card A B]
  apply interp
  intro u
  let F := (X : Polynomial Series) • A.map C + B.map C
  have he : (evalRingHom (kC u)).mapMatrix F = (kC u) • A+B := by
    ext i j : 1
    change eval (kC u) (F i j)=_
    simp [F]
    exact mul_comm _ _
  change z^v ∣ (evalRingHom (kC u)) F.det
  rw [RingHom.map_det,he]
  exact hd u

theorem turn_valuation {A B : Matrix ι ι Series} {h : ℕ}
    (hd : ∃ k ≤ h, cf k A.det ≠ 0) :
    ∃ u : ℚ, ∃ k ≤ h, cf k ((kC u) • A+B).det ≠ 0 := by
  by_contra! h0
  have he : ∀ u : ℚ, z^(h+1) ∣ ((kC u) • A+B).det :=
    fun u => PowerSeries.X_pow_dvd_iff.mpr (fun i hi => h0 u i (by omega))
  obtain ⟨k,hk,hc⟩ := hd
  exact hc (PowerSeries.X_pow_dvd_iff.mp (turn he) k (by omega))

theorem turn_low {A : Matrix ι ι Poly} {B : Matrix ι ι Series} {h : ι → ℕ}
    (ha : A.det ≠ 0) (hd : ∀ i j, (A i j).natDegree ≤ h i) :
    ∃ u : ℚ, ∃ k ≤ ∑ i, h i, cf k ((kC u) • (A.map incl)+B).det ≠ 0 := by
  apply turn_valuation
  refine ⟨A.det.natDegree,row_degree hd,?_⟩
  rw [show (A.map incl).det = incl A.det from (incl.map_det A).symm,
    incl,coeToPowerSeries.ringHom_apply,cf,Polynomial.coeff_coe,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr ha

end
#print axioms interp
#print axioms turn
#print axioms turn_low
end E68.Torus
