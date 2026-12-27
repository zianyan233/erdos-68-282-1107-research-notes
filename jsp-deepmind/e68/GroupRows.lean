import GroupMax
import Mathlib.Algebra.Polynomial.Eval.Degree

namespace E68.Grouped
open Finset Polynomial
noncomputable section
set_option maxHeartbeats 920000
variable {K ι : Type*} [Field K]
variable {s : Size K} {t u : Finset ι} {z c : ι → K} {i j : ι} {P : K → K} {M : ℝ}

def moment (u : Finset ι) (z c : ι → K) (P : K → K) (k : ℕ) :=
  ∑ j ∈ u, c j * P (z j) * z j ^ (k+1)

def scored (z c : ι → K) (P : K → K) (g : K[X]) (j : ι) :=
  c j * P (z j) * z j * g.eval (z j)

theorem roll {g : K[X]} {r : ℕ} (hg : g.natDegree < r) (u : Finset ι)
    (z c : ι → K) (P : K → K) :
    ∑ j ∈ u, scored z c P g j =
      ∑ k ∈ range r, g.coeff k * moment u z c P k := by
  simp_rw [scored,eval_eq_sum_range' hg, moment,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [pow_succ]
  ring

variable [DecidableEq ι]
theorem roll_pick (hi : i ∈ t) (h : Clean s t z) (c : ι → K) (P : K → K)
    {B : ℝ} (hb : 0 < B)
    (he : ∀ k < #t, s.w (moment u z c P k) < B) :
    s.w (∑ j ∈ u, scored z c P (grid z (t.erase i)) j) < B := by
  have hd : (grid z (t.erase i)).natDegree < #t := by
    rw [grid,natDegree_finsetProd_X_sub_C_eq_card,card_erase_of_mem hi]
    have := card_pos.mpr (show t.Nonempty from ⟨i,hi⟩)
    omega
  rw [roll hd]
  apply s.sum_lt hb
  intro k hk
  rw [s.mul]
  have hh := grid_coeff s (t:=t.erase i) (z:=z) (fun j hj => (h.hi _ (mem_erase.mp hj).2).le) k
  exact lt_of_le_of_lt (mul_le_of_le_one_left (s.nonneg _) hh) (he k (mem_range.mp hk))

theorem row_size (hi : i ∈ t) (h : Clean s t z) (hu : t ⊆ u)
    (hs : ∀ j ∈ u, j ∉ t → ∀ k ∈ t, s.w (z j) < s.w (z k))
    (hc : ∀ j ∈ u, s.w (c j) = 1)
    (hp : 0 < s.w (P (z i)))
    (ht : ∀ y, (∀ j ∈ t, s.w y < s.w (z j)) → s.w (P y) ≤ s.w (P (z i))) :
    s.w (∑ j ∈ u, scored z c P (grid z (t.erase i)) j) =
      s.w (P (z i)) * s.w (z i) * s.w (pivot z t i) := by
  let g := grid z (t.erase i)
  have hv : s.w (scored z c P g i) = s.w (P (z i)) * s.w (z i) * s.w (pivot z t i) := by
    simp only [scored,s.mul,hc i (hu hi),one_mul,pivot,g]
  have ha : 0 < s.w (scored z c P g i) := by
    rw [hv]
    exact mul_pos (mul_pos hp (h.lo i hi)) (h.sp_pos hi)
  rw [← add_sum_erase _ _ (hu hi), ← hv]
  apply s.dominant ha
  intro j hj
  obtain ⟨hne,hj'⟩ := mem_erase.mp hj
  by_cases hjt : j ∈ t
  · have he : g.eval (z j) = 0 := by
      rw [show g = grid z (t.erase i) by rfl,grid_eval]
      exact prod_eq_zero (mem_erase.mpr ⟨hne,hjt⟩) (sub_self _)
    change s.w (scored z c P g j) < s.w (scored z c P g i)
    simpa only [scored,he,mul_zero,s.zero] using ha
  · have hl := hs j hj' hjt
    have h1 := grid_y s (t:=t.erase i) (z:=z) (y:=z j) (fun k hk => hl _ (mem_erase.mp hk).2)
    rw [hv, scored,s.mul,s.mul,s.mul,hc j hj',one_mul]
    apply lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_right (ht (z j) hl)
      (s.nonneg (z j))) (h1.trans (h.volume hi hi)) (s.nonneg _)
      (mul_nonneg hp.le (s.nonneg _)))
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (hl i hi) hp) (h.sp_pos hi)

#print axioms row_size
end
end E68.Grouped
