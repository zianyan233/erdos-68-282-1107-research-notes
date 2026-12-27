import LaneSignal
namespace E68.Lane
open Finset PowerSeries E68.Vert
noncomputable section
set_option maxHeartbeats 1550000
variable {ι : Type} {F Z : Ser} {n b : ℕ}

theorem part (hF : F.constantCoeff = 0) (G : Ser) (hn : n ≤ b) :
    coeff n (atS F G) = coeff n (put b (fun i => coeff i G) F) := by
  rw [section_at hF]
  simp only [put,map_sum,coeff_C_mul]
  apply sum_subset (range_mono (Nat.succ_le_succ hn))
  intro k _ hk
  have h : ¬ k ≤ n := by simpa using hk
  obtain ⟨L,rfl⟩ := X_dvd_iff.mpr hF
  rw [mul_pow,coeff_X_pow_mul',ite_eq_right h,mul_zero]

theorem contract (hu : Undo F Z) (hf : mass b F ≤ 1) (G : Ser) :
    mass b G ≤ mass b (atS Z G) := by
  have he : mass b G = mass b (put b (fun i => coeff i (atS Z G)) F) := by
    unfold mass
    apply sum_congr rfl
    intro i hi
    have h := part hu.low (atS Z G) (b:=b) (n:=i) (by simpa using hi)
    rw [hu.returned] at h
    rw [h]
  rw [he]
  exact put_le _ _ hf

theorem vanish (hu : Undo F Z) (D : ℝ) (A : Deck ι) (i : ι) :
    matrix F Z D A 0 i = 0 := by
  have h : (atS Z (block F D (A.j i))).constantCoeff = 0 :=
    constantCoeff_subst_eq_zero hu.low' _ (block_low _ _ _)
  rw [matrix,coeff_zero_eq_constantCoeff_apply,map_mul,h,mul_zero]

theorem mass_mono (hn : n ≤ b) (T : Ser) : mass n T ≤ mass b T :=
  sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hn))
    (fun _ _ _ => abs_nonneg _)

#print axioms part
#print axioms contract
#print axioms vanish
end
end E68.Lane
