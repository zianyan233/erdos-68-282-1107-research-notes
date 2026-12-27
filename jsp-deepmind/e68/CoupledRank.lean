import CoupledProp
import CoupledTower
namespace E68.Coupled
open Matrix Finset Polynomial
noncomputable section
set_option maxHeartbeats 1600000
variable {ι : Type} [Fintype ι] {r : ℕ}

def quiet (R : Series) (L : ℕ) := ∀ t < L, PowerSeries.coeff t R = 0

theorem quiet_tower {P : Row ι} {G : ι → Series} {S : Sys ι} {L : ℕ}
    (hg : solves S G) (h : quiet (jet G P) L) (m : ℕ) :
    quiet (jet G (tower S P m)) L := by
  induction m with
  | zero => exact h
  | succ m ih =>
    intro t ht
    rw [tower,jet_flow hg,ih t ht,mul_zero]

theorem good.const_zero {U : Fin r → Row ι} {J : Fin r → ι} {Q : Row ι} 
    {G : ι → Series} {L : ℕ} (h : good U J Q) (he : (cut U J).det ≠ 0)
    (hv : (cut U J).det.natDegree < L) (hq : ∀ i, quiet (jet G (U i)) L) :
    PowerSeries.coeff 0 (jet G Q) = 0 := by
  obtain ⟨c,hc⟩ := h.clear
  let d := (cut U J).det
  have hh : quiet ((d:Series)*jet G Q) L := by
    intro t ht
    unfold d
    rw [←jet_scale,hc,jet_sum,map_sum]
    refine sum_eq_zero ?_
    intro i _
    rw [jet_scale]
    exact PowerSeries.coeff_mul_of_lt_order
      (lt_of_lt_of_le (by exact_mod_cast ht) (PowerSeries.nat_le_order _ _ (hq i)))
  by_contra hn
  have h₀ := PowerSeries.order_le 0 hn
  have hd : PowerSeries.coeff d.natDegree (d:Series) ≠ 0 := by
    rw [Polynomial.coeff_coe,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr he
  have hl := PowerSeries.nat_le_order _ L hh
  rw [PowerSeries.order_mul] at hl
  have ht := hl.trans (add_le_add (PowerSeries.order_le _ hd) h₀)
  simp only [Nat.cast_zero,add_zero] at ht
  exact (not_le.mpr hv) (by exact_mod_cast ht : L ≤ d.natDegree)

theorem advance {P : Row ι} {G : ι → Series} {S : Sys ι} {L N : ℕ}
    (hg : solves S G) (hp : ∀ j, (P j).natDegree ≤ N)
    (hn : jet G P ≠ 0) (h : quiet (jet G P) L) (hv : cost N r < L)
    (hf : full S P r) : full S P (r+1) := by
  obtain ⟨J,hJ⟩ := hf
  by_contra he
  have hF (i : Fin r) : good (basis S P r) J (flow S (basis S P r i)) := by
    show good (basis S P r) J (tower S P (r-(i.val+1)+1))
    exact old_or_next J he (by omega)
  have hd := (det_deg S hp J).trans_lt hv
  have hh (Q) (hq : good (basis S P r) J Q) : PowerSeries.coeff 0 (jet G Q) = 0 :=
    hq.const_zero hJ hd (fun i => quiet_tower hg h (r-(i.val+1)))
  have hP : good (basis S P r) J P := old_or_next J he (Nat.zero_le r)
  apply hn
  apply PowerSeries.ext
  intro n
  rw [propagate hg hJ hF hh n P hP,map_zero]

theorem multiplicity {P : Row ι} {G : ι → Series} {S : Sys ι} {L N : ℕ}
    (hg : solves S G) (hp : ∀ j, (P j).natDegree ≤ N)
    (hn : jet G P ≠ 0) (h : quiet (jet G P) L) (hv : cost N r < L) :
    full S P (r+1) := by
  induction r with
  | zero => exact advance hg hp hn h hv (full_zero S P)
  | succ r ih =>
    exact advance hg hp hn h hv (ih ((cost_mono N (Nat.le_succ r)).trans_lt hv))

#print axioms good.const_zero
#print axioms advance
#print axioms multiplicity
end
end E68.Coupled
