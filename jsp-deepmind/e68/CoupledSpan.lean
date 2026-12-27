import CoupledPower
import Mathlib.Data.Fintype.Pigeonhole
namespace E68.Coupled
open Finset Polynomial Matrix
noncomputable section
set_option maxHeartbeats 1750000
variable {ι : Type} [Fintype ι] {L N r : ℕ} {S : Sys ι} {P : Row ι} {G : ι → Series}

theorem all_good (he : Fintype.card ι = r) (U : Fin r → Row ι) (J : Fin r → ι)
    (Q : Row ι) : good U J Q := by
  intro a
  let f : Fin (r+1) → ι := Fin.cons a J
  obtain ⟨i,j,hij,h⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [he])
  apply det_zero_of_column_eq hij
  intro x
  change (Fin.cons Q U : Fin (r+1) → Row ι) x (f i) =
    (Fin.cons Q U : Fin (r+1) → Row ι) x (f j)
  rw [h]

theorem det_quiet {U : Fin r → Row ι} {J : Fin r → ι}
    (he : Fintype.card ι = r) (b : ι) (hb : G b = 1)
    (hq : ∀ i, quiet (jet G (U i)) L) : X^L ∣ (cut U J).det := by
  classical
  let E : Row ι := fun i => if i=b then 1 else 0
  have h1 : jet G E = 1 := by
    rw [jet,sum_eq_single_of_mem b (mem_univ b)]
    · simp [E,hb]
    · intro j _ hj;simp [E,hj]
  obtain ⟨c,hc⟩ := (all_good he U J E).clear
  rw [X_pow_dvd_iff]
  intro n hn
  rw [←Polynomial.coeff_coe]
  have ha := congrArg (jet G) hc
  rw [jet_scale,h1,mul_one,jet_sum] at ha
  rw [ha,map_sum]
  refine sum_eq_zero ?_
  intro i _
  rw [jet_scale]
  exact PowerSeries.coeff_mul_of_lt_order
    (lt_of_lt_of_le (by exact_mod_cast hn) (PowerSeries.nat_le_order _ _ (hq i)))

theorem span_test (he : Fintype.card ι = r) (hg : solves S G) (b : ι) (hb : G b = 1)
    (hd : ∀ i, (P i).natDegree ≤ N) (h : quiet (jet G P) L)
    (hh : full S P r) {v : ι → ℚ} (hv : dark S v P (r + (cost N r - L))) :
    v = 0 := by
  classical
  obtain ⟨J,hJ⟩ := hh
  have ha := det_deg S hd J
  have hd0 := det_quiet (U:=basis S P r) (J:=J) he b hb
    (fun i => quiet_tower hg h (r-(i.val+1)))
  have h1 (i : Fin r) : dark S v (basis S P r i) (cost N r - L + 1) := by
    intro m hm
    rw [basis,tower_at]
    exact hv _ (by omega)
  funext i
  let E : Row ι := fun j => if j=i then 1 else 0
  obtain ⟨c,hc⟩ := (all_good he (basis S P r) J E).clear
  have h2 : dark S v ((cut (basis S P r) J).det • E) (cost N r - L + 1) := by
    rw [hc]
    exact dark.sigma univ (fun j => (h1 j).scale (c j))
  have ht := dark.peel hJ ha hd0 h2
  rw [test,sum_eq_single_of_mem i (mem_univ i)] at ht
  · simpa [E] using ht
  · intro j _ hj;simp [E,hj]

#print axioms det_quiet
#print axioms span_test
end
end E68.Coupled
