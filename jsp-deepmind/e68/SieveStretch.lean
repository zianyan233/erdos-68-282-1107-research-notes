import SieveCell
namespace E68.Sieve
open Real
noncomputable section
set_option maxHeartbeats 1250000

theorem stretch (p : ℝ → ℝ) (h : ∀ x, 4*p x ≤ p (2*x))
    (u : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ x, p x ≤ ε*x^2+M) (x : ℝ) :
    p x ≤ 0 := by
  by_contra! hx
  let ε := p x / (x^2+1)
  have hp : 0 < ε := by unfold ε;positivity
  have he : p x = ε*(x^2+1) := by unfold ε;field_simp
  obtain ⟨M,hM⟩ := u ε hp
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (M/ε) (by norm_num : 1 < (4:ℝ))
  have ha (k : ℕ) : 4^k*p x ≤ p (2^k*x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
      exact le_trans (by gcongr) (h _)
  have h1 := (ha n).trans (hM _)
  have h2 : ((2:ℝ)^n*x)^2=4^n*x^2 := by rw [mul_pow,←pow_mul,mul_comm n,pow_mul];norm_num
  rw [he,h2] at h1
  rw [div_lt_iff₀ hp] at hn
  linarith

theorem upgrade {L : ℝ → ℝ} (hl : ∀ x, 0 < L x)
    (h : ∀ x, L x^4 ≤ L (2*x)*L 0^3) {c : ℝ} (hc : 0 < c)
    (u : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ x, L x ≤ exp (-(1-ε)*c*x^2)*C) (x : ℝ) :
    L x ≤ exp (-c*x^2)*L 0 := by
  let p := fun t => log (L t) + c*t^2 - log (L 0)
  have hh (a : ℝ) : 4*p a ≤ p (2*a) := by
    have hv := Real.log_le_log (by have := hl a; positivity) (h a)
    rw [log_mul (hl _).ne' (pow_ne_zero _ (hl _).ne'),log_pow,log_pow] at hv
    norm_num at hv
    unfold p
    linarith
  have hb (d : ℝ) (hd : 0 < d) : ∃ M : ℝ, ∀ t, p t ≤ d*t^2 + M := by
    let ε := min 1 (d/c)
    obtain ⟨C,hC,h⟩ := u ε (lt_min one_pos (by positivity)) (min_le_left _ _)
    refine ⟨log C-log (L 0),fun t => ?_⟩
    have h1 := Real.log_le_log (hl _) (h t)
    rw [log_mul (exp_pos _).ne' hC.ne',log_exp] at h1
    have he : ε*c ≤ d := (le_div_iff₀ hc).mp (min_le_right _ _)
    unfold p
    linarith [mul_le_mul_of_nonneg_right he (sq_nonneg t)]
  apply (Real.log_le_log_iff (hl x) (mul_pos (exp_pos _) (hl 0))).mp
  rw [log_mul (exp_pos _).ne' (hl 0).ne',log_exp]
  have hhx := stretch p hh hb x
  unfold p at hhx
  linarith

#print axioms stretch
#print axioms upgrade
end
end E68.Sieve
