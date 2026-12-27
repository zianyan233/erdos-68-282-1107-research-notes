import PhaseTape

namespace E68.Phase
noncomputable section
set_option maxHeartbeats 1200000

/-- 所有格向量的下界，包括 K=0；最后一维不取模。 -/
theorem lower {f : ℕ → ℝ} {A C ε : ℝ} (hf : Tape f A C)
    {t : ℤ} {z : ℕ → ℤ} {K : ℕ}
    (ht : t ≠ 0 ∨ ∃ i < K, z i ≠ 0)
    (he : ∀ i < K, |(t:ℝ)*f i-z i| ≤ ε)
    (hk : |(t:ℝ)*f K| ≤ ε) : 1 ≤ (1+C*A)*ε := by
  have hp : 0 < A := by linarith [hf.large]
  have hc : 0 < C := by linarith [hf.one]
  have hε := (abs_nonneg _).trans hk
  by_contra! hh
  have h : ∀ i ≤ K, |(t:ℝ)*f i| ≤ ε ∧ (i < K → z i = 0) := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => exact ⟨hk, by omega⟩
    | of_succ i hi ih =>
      have hi' : i < K := by omega
      have hle : f i ≤ C*A*f (i+1) := by
        refine (hf.high i).trans ?_
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hf.low (i+1))
          (by positivity : 0 ≤ C*A))
        rw [pow_succ A (i+1)];field_simp
      have ht' : |(t:ℝ)*f i| ≤ C*A*ε := by
        rw [abs_mul,abs_of_pos (hf.pos _)]
        refine (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans ?_
        rw [mul_left_comm,←abs_of_pos (hf.pos (i+1)),←abs_mul]
        exact mul_le_mul_of_nonneg_left ih.1 (by positivity)
      have hz : |(z i:ℝ)| < 1 := by
        have hz' := abs_sub ((t:ℝ)*f i) ((t:ℝ)*f i-z i)
        rw [sub_sub_cancel] at hz'
        linarith only [hh,ht',he i hi',hz']
      have h0 : |z i| < (1:ℤ) := by exact_mod_cast hz
      rw [abs_lt] at h0
      have h1 : z i = 0 := by omega
      exact ⟨by simpa [h1] using he i hi',fun _ => h1⟩
  rcases ht with ht | ⟨i,hi,hn⟩
  · have ht' : (1:ℝ) ≤ |(t:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |t| by have := abs_pos.mpr ht; omega)
    have h1 := (h 0 (by omega)).1
    rw [abs_mul,abs_of_pos (hf.pos _)] at h1
    have h2 := (hf.low 0).trans ((le_mul_of_one_le_left (hf.pos _).le ht').trans h1)
    rw [pow_one,div_le_iff₀ hp] at h2
    have h3 := mul_le_mul_of_nonneg_right (show A ≤ 1+C*A by
      linarith [le_mul_of_one_le_left hp.le hf.one]) hε
    linarith only [h2,h3,hh]
  · exact hn ((h i hi.le).2 hi)

end
#print axioms lower
end E68.Phase
