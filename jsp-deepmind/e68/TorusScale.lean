import TorusVolume
namespace E68.Torus
open E68.Coupled E68.Prism E68.Sail Polynomial
noncomputable section
set_option maxHeartbeats 1750000

abbrev expZ := se 0
abbrev expNeg := PowerSeries.invOfUnit expZ 1

theorem expZ_inv : expZ*expNeg=1 := by
  apply PowerSeries.mul_invOfUnit
  rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,se_at,ec_zero];rfl

theorem fact_unit (n : ℕ) : fact n * kC (n.factorial:ℚ)⁻¹=1 := by
  rw [fact,←map_mul,mul_inv_cancel₀ (by positivity),map_one]

theorem E_shift (n : ℕ) : G n 1 0 = se n - 1 := by
  apply PowerSeries.ext
  intro j
  change cf j _ = cf j _
  rw [at_G,map_sub,term]
  cases j with
  | zero => simp [cf,se_at,ec_zero]
  | succ j =>
    rw [ite_eq_left (by simp),atom_plain (by decide) (m:=n+(j+1)) (by simp)]
    simp [cf,se_at,ec,PowerSeries.coeff_one,div_eq_mul_inv]

def frontE (n : ℕ) : Series := z^n-(ce n:Series)

theorem E_true (n : ℕ) : z^n * G n 1 0 + frontE n = fact n*expZ := by
  rw [frontE,E_shift,mul_sub,gauge_e];unfold expZ;ring

def par (n : ℕ) (u : Series) := u * expNeg * kC (n.factorial:ℚ)⁻¹
def s (n : ℕ) (u : Series) := 1+par n u*z^n
def b (n : ℕ) (u : Series) := par n u*frontE n

theorem s_unit {n : ℕ} (hn : 0<n) (u : Series) : IsUnit (s n u) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp [s,z,hn.ne']

theorem vary (n : ℕ) (u : Series) : G n 1 0 * s n u + P n 0 * b n u = G n 1 0 + u := by
  rw [P_zero,one_mul,b,s]
  calc
    _ = G n 1 0 + par n u * (z^n * G n 1 0 + frontE n) := by ring
    _ = _ := by
      rw [E_true,par]
      conv_lhs => rhs;rw [show u*expNeg*kC (n.factorial:ℚ)⁻¹*(fact n*expZ)=
        u*(fact n*kC (n.factorial:ℚ)⁻¹)*(expZ*expNeg) by ring]
      rw [fact_unit,expZ_inv,mul_one,mul_one]

theorem twin_vary (n : ℕ) (u f g : Series) :
    (G n 1 0 * s n u + P n 0 * b n u) * f +
      P n 1 * (G n 1 0 * s n u + P n 0 * b n u) * g =
    (G n 1 0 * f + P n 1 * G n 1 0 * g) + u * (f + P n 1*g) := by
  rw [vary];ring

theorem twin_dvd (n : ℕ) (f g : Series) : z^n ∣ (f+P n 1*g)-f := by
  rw [add_sub_cancel_left,P,one_mul]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

end
#print axioms E_true
#print axioms s_unit
#print axioms vary
#print axioms twin_vary
#print axioms twin_dvd
end E68.Torus
