import PhaseNet

namespace E68.Phase
open Finset
noncomputable section
set_option maxHeartbeats 1200000

theorem radnonneg {f : ℕ → ℝ} {A C : ℝ} (hf : Tape f A C) (k : ℕ) :
    0 ≤ radius f 1 k := by
  unfold radius; have hh : 0 ≤ ∑ j ∈ range k, 1/f j :=
    sum_nonneg (fun i _ => one_div_nonneg.mpr (hf.pos _).le)
  positivity

theorem rad_bound {f : ℕ → ℝ} {A C : ℝ} (hf : Tape f A C) (k : ℕ) :
    f k * radius f 1 k ≤ C/(A-1) := by
  have hA : 0 < A-1 := by linarith [hf.large]
  have ha : 0 < A := by linarith
  have hc : 0 < C := by linarith [hf.one]
  refine (mul_le_mul_of_nonneg_right (hf.high k) (radnonneg hf k)).trans ?_
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hA]
  calc
    _ = C*((A-1)*radius f 1 k) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hc.le
      linarith only [radius_cost hf k,show 0 < A^(k+1) by positivity]

theorem factor_rad {f : ℕ → ℝ} {A C : ℝ} (hf : Tape f A C) (j : ℕ) :
    1 / f j + radius f 1 j ≤ A^(j+1)*A/(A-1) := by
  have hA : 0 < A-1 := by linarith [hf.large]
  have ha : 0 < A := by linarith
  have hp := one_div_le_one_div_of_le (by positivity : 0 < 1/A^(j+1)) (hf.low j)
  rw [one_div_one_div] at hp
  refine (add_le_add_left hp _).trans ?_
  rw [le_div_iff₀ hA]
  linarith only [radius_cost hf j,show 0 < A^(j+1) by positivity]

/-- Column j+1 starts with an unrestricted integer t; row i+1 equals 0
    below the diagonal, and the diagonal entry is 1. -/
theorem column {f : ℕ → ℝ} {A C : ℝ} (hf : Tape f A C) (j : ℕ) :
    ∃ (t : ℤ) (u : ℕ → ℤ), (j = 0 → t = 1) ∧
      (∀ i, j ≤ i → u i = 0) ∧ (∀ i, j = i+1 → u i = 1) ∧
      ∀ i, |(t:ℝ)*f i-u i| ≤ C/(A-1) := by
  have hA : 0 < A-1 := by linarith [hf.large]
  have ha : 0 < A := by linarith
  have ha' : 1 ≤ A := by linarith
  have hc : 0 < C := by linarith [hf.one]
  cases j with
  | zero =>
    refine ⟨1,fun _ => 0,fun _ => rfl, fun _ _ => rfl, fun i h => by omega,?_⟩
    intro i
    rw [Int.cast_one,Int.cast_zero,one_mul,sub_zero,abs_of_pos (hf.pos _)]
    exact (hf.high i).trans (div_le_div_of_nonneg_left hc.le hA (by
      linarith [le_self_pow₀ ha' (by omega : i+1 ≠ 0)]))
  | succ j =>
    obtain ⟨n,hn,hu⟩ := cover hf.pos (fun _ => 0) (by decide : 0 < 1) 0 j (1/f j)
    simp only [Int.natCast_one,one_mul,zero_add,sub_zero] at hn hu
    have ht : |(n:ℝ)| ≤ A^(j+1)*A/(A-1) := by
      apply le_trans _ (factor_rad hf j)
      have hh := abs_sub_le (n:ℝ) (1/f j) 0
      rw [sub_zero,sub_zero,abs_of_pos (one_div_pos.mpr (hf.pos j))] at hh
      linarith
    have hx (i : ℕ) : ∃ u : ℤ, (j+1 ≤ i → u = 0) ∧ (j+1 = i+1 → u = 1) ∧
        |(n:ℝ)*f i-u| ≤ C/(A-1) := by
      rcases lt_trichotomy i j with h|rfl|h
      · obtain ⟨u,he⟩ := hu i h
        exact ⟨u,by omega,by omega,he.trans (rad_bound hf _)⟩
      · refine ⟨1,by omega,by simp,?_⟩
        rw [Int.cast_one,show (n:ℝ)*f i-1 = f i*((n:ℝ)-1/f i) by
          rw [mul_sub,mul_one_div,div_self (hf.pos i).ne',mul_comm],abs_mul,abs_of_pos (hf.pos _)]
        exact (mul_le_mul_of_nonneg_left hn (hf.pos i).le).trans (rad_bound hf _)
      · refine ⟨0,by simp,by omega,?_⟩
        rw [Int.cast_zero,sub_zero,abs_mul,abs_of_pos (hf.pos _)]
        have hu' : f i ≤ C/A^(j+1+1) := (hf.high i).trans
          (div_le_div_of_nonneg_left hc.le (by positivity) (pow_le_pow_right₀ ha' (by omega)))
        refine (mul_le_mul ht hu' (hf.pos _).le (by positivity)).trans ?_
        rw [pow_succ A (j+1)]
        exact le_of_eq (by field_simp)
    choose u h1 h2 h3 using hx
    exact ⟨n,u,by omega,h1,h2,h3⟩

end
#print axioms rad_bound
#print axioms column
end E68.Phase
