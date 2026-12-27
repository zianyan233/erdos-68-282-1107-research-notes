import FiberRoot
namespace E68.Fiber
open Finset
noncomputable section
set_option maxHeartbeats 1550000

variable {r n D : ℕ}

def cost (n D : ℕ) (P Q : Exp r → ℤ) : ℝ :=
  ∑ b ∈ block r r, (D:ℝ) * |(pf P r b:ℝ) - Q b| / (wt n b:ℝ)

def paid (n D : ℕ) (Q : Exp r → ℤ) :=
  ∀ b ∈ block r r, Q b ≠ 0 → wt n b ∣ D

theorem mass_bound (hr : 0 < r) (P : Exp r → ℤ) :
    (r:ℝ) * |(P 0:ℝ)| ≤ ∑ b ∈ block r r, |(pf P r b:ℝ)| := by
  have hζ := Complex.isPrimitiveRoot_exp r hr.ne'
  have he := norm_sum_le (block r r)
    (fun b => (Complex.exp (2 * Real.pi * Complex.I / r)) ^ label b * (pf P r b:ℂ))
  rw [show (∑ b ∈ block r r,
      (Complex.exp (2 * Real.pi * Complex.I / r)) ^ label b * (pf P r b:ℂ)) =
      r * (P 0:ℂ) from sieve_pf hζ hr P] at he
  simpa only [norm_mul,norm_pow,hζ.norm'_eq_one hr.ne',one_pow,one_mul,
    Complex.norm_natCast,Complex.norm_intCast] using he

theorem Z7 (hr : 0 < r) (P : Exp r → ℤ) {Q : Exp r → ℤ}
    (hQ : paid n D Q) (hd : ¬ n.factorial^r ∣ D) :
    (r:ℝ) * |(P 0:ℝ)| * D / ((n+r-1).factorial:ℝ)^r ≤ cost n D P Q := by
  calc
    _ ≤ (∑ b ∈ block r r, |(pf P r b:ℝ)|) * D / ((n+r-1).factorial:ℝ)^r := by
      gcongr
      exact mass_bound hr P
    _ ≤ _ := by
      rw [div_eq_mul_inv,Finset.sum_mul,Finset.sum_mul,cost]
      simp_rw [←div_eq_mul_inv]
      apply sum_le_sum
      intro b hb
      have hq : Q b = 0 := by_contra (fun h => hd ((wt_dvd hb n).trans (hQ b hb h)))
      rw [hq, Int.cast_zero,sub_zero,mul_comm]
      apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast wt_pos n b)
      exact_mod_cast wt_le hb n

theorem required (hr : 0 < r) {P Q : Exp r → ℤ} (hp : P 0 ≠ 0)
    (hQ : paid n D Q) (hx : cost n D P Q < (D:ℝ)/((n+r-1).factorial:ℝ)^r) :
    n.factorial^r ∣ D := by
  by_contra hd
  have h1 : (1:ℝ) ≤ |(P 0:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |P 0| from abs_pos.mpr hp)
  have h2 : (1:ℝ) ≤ r := by exact_mod_cast hr
  apply (not_le.mpr hx)
  apply le_trans _ (Z7 hr P hQ hd)
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity)
    (one_le_mul_of_one_le_of_one_le h2 h1)) (by positivity)

#print axioms mass_bound
#print axioms Z7
#print axioms required
end
end E68.Fiber
