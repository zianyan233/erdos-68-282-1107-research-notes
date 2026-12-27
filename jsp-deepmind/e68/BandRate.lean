import BandEuler

namespace E68.Bands
open E68.Differences
noncomputable section
set_option maxHeartbeats 950000

def I (n d : ℕ) := Δ d (source d) n
def budget (n d : ℕ) := 2^d * (scale n d * (n+d+d).choose d)

theorem scale_pos (n t : ℕ) : 0 < scale n t :=
  lt_of_lt_of_le (by positivity : 0 < (n+1)^t) (Nat.pow_succ_le_ascFactorial _ t)

theorem scale_mono {n t u : ℕ} (h : t ≤ u) : scale n t ≤ scale n u := by
  induction u, h using Nat.le_induction with
  | base => exact le_rfl
  | succ u _ ih =>
    rw [scale_succ]
    exact ih.trans (Nat.le_mul_of_pos_left _ (by omega))

theorem upper (n d : ℕ) : (scale (n+d) d:ℝ)*I n d ≤ 2 := by
  have hb := (diff_bound (by decide : 1 ≤ 1) d (n+d) 0).2
  rw [Nat.zero_add,normalized] at hb
  rw [scale,Nat.ascFactorial_eq_factorial_mul_choose,Nat.cast_mul,I]
  norm_num at hb
  linarith only [hb]

theorem lower (n d : ℕ) : 1 ≤ (scale (n+d) (d+1):ℝ)*I n d := by
  have hs := sum_diff (by decide : 1 ≤ 1) d (n+d)
  have hl : Δ d (piece 1 0) (n+d) ≤ Δ d (r 1) (n+d) := by
    rw [← hs.tsum_eq]
    exact hs.summable.le_tsum 0
      (fun t _ => (piece_posdif (by decide : 1 ≤ 1) t d (n+d)).le)
  rw [show piece 1 0 = (fun i : ℕ => 1/((i:ℝ)+1)) by
    funext j; rw [piece_zero,pow_one],inv_formula,normalized,
    show n+d+d+1 = n+d+(d+1) by omega,← Nat.factorial_mul_ascFactorial (n+d) (d+1),
    Nat.cast_mul] at hl
  change _ ≤ _ * I n d at hl
  change _ / ((↑(n+d).factorial:ℝ) * ↑(scale (n+d) (d+1))) ≤ _ at hl
  have hp : 0 < (↑(scale (n+d) (d+1)):ℝ) := by exact_mod_cast scale_pos _ _
  field_simp at hl
  linarith only [hl]

theorem I_pos (n d : ℕ) : 0 < I n d := by
  have hu : 0 < (↑(scale (n+d) (d+1)):ℝ) := by exact_mod_cast scale_pos _ _
  exact pos_of_mul_pos_right (zero_lt_one.trans_le (lower n d)) hu.le

theorem aff (n d j h : ℕ) (hn : 1 ≤ n) (hj : j+h ≤ d) :
    ∃ B C : ℤ, Δ h (source d) (n+j) = B*r 1 n + C ∧
      |B| ≤ (↑(2^h * (scale n d * (n+d+d).choose d):ℕ) : ℤ) := by
  induction h generalizing j with
  | zero =>
    let a := (n+j+d).choose d
    refine ⟨↑(a * scale n j), (a:ℤ)*((↑(scale n j):ℤ)*U n - U (n+j)), ?_, ?_⟩
    · simp only [Δ, source]
      push_cast
      have he := congrArg (fun x : ℝ => (a:ℝ)*x) (move n j hn)
      dsimp [a] at he ⊢
      linarith only [he]
    · rw [abs_of_nonneg (by positivity),pow_zero,one_mul]
      norm_cast
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul (scale_mono (by omega)) (Nat.choose_le_choose d (by omega))
  | succ h ih =>
    obtain ⟨B,C,he,hb⟩ := ih j (by omega)
    obtain ⟨D,E,hf,hd⟩ := ih (j+1) (by omega)
    refine ⟨B-D,C-E,?_,?_⟩
    · rw [Δsucc,show n+j+1=n+(j+1) by omega,he,hf]
      push_cast; ring
    · refine (abs_sub _ _).trans ((add_le_add hb hd).trans ?_)
      rw [pow_succ]
      push_cast
      linarith

theorem integral (n d : ℕ) (hn : 1 ≤ n) :
    ∃ B C : ℤ, I n d = B*r 1 n + C ∧ |B| ≤ (budget n d:ℤ) := by
  simpa [I,budget] using aff n d 0 d hn (by omega)

end
#print axioms upper
#print axioms lower
#print axioms integral
end E68.Bands
