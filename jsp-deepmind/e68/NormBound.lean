import NormFinite

namespace E68.Normalize
open Polynomial
set_option maxHeartbeats 1550000

theorem power_bound {U V : ℤ[X]} {μ D H N T t B : ℕ} {s L a b : ℤ}
    (h0 : U.coeff 0 = 0) (h1 : V.coeff 0 ≠ 0)
    (hdu : U.natDegree = μ) (hdv : V.natDegree = μ)
    (hU : len U ≤ T) (hV : len V ≤ T)
    (hs : 1 ≤ s) (hL : 1 ≤ L)
    (hu : |U.eval s| ≤ L * s ^ μ) (hv : |V.eval s| ≤ L * s ^ μ)
    (hlu : s ^ μ ≤ L * |U.eval s|) (hlv : s ^ μ ≤ L * |V.eval s|)
    (ht : D < t) (hH : H < t*μ)
    (hc : (2*(2*N*T^t)+1)^(D+H+1) < N ^ (D+1) * N ^ (D+1))
    (hb : b ≠ 0) (hB : |b| ≤ s ^ B)
    (ha : s ^ (D+H) * |a * V.eval s ^ t - b * U.eval s ^ t| ≤ s ^ B * |V.eval s| ^ t) :
    s ^ H ≤ 8 * (N:ℤ) * (T * 4 ^ (μ+1) * L ^ 3) ^ t * s ^ (B+2*μ*(2*μ+D-H)) := by
  have hs0 : 0 < s := by omega
  have hu0 : U.eval s ≠ 0 := by
    intro he
    rw [he,abs_zero,mul_zero] at hlu
    exact not_lt.mpr hlu (by positivity)
  have hv0 : V.eval s ≠ 0 := by
    intro he
    rw [he,abs_zero,mul_zero] at hlv
    exact not_lt.mpr hlv (by positivity)
  obtain ⟨Q,P,hp,hd,hq,hp',hq',hgap⟩ := small_pair hdu hdv
    (by rintro rfl;exact hu0 eval_zero) hU hV hH hc
  obtain ⟨j,_,hh⟩ := lower h0 h1 hu0 hv0 hdu hdv hp hd ht hgap a hb
  let R : ℤ := 2*(2*N*T^t)*4^(t*(μ+1))
  have hR : 0 ≤ R := by dsimp only [R];positivity
  have hD : t*μ+D ≤ t*(μ+1) := by rw [Nat.mul_add,Nat.mul_one];omega
  have hA : |(taylor s (Q * U ^ t)).coeff j| ≤ R * s ^ (t*μ+D) := by
    have he := (hq'.powMul hU t).shorten (h := 0) (by simpa using deg_limit hq hdu t) hD hs j
    rw [pow_zero,one_mul] at he
    refine he.trans ?_
    dsimp only [R]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) (by decide)) (by positivity)) (by positivity)
  have hF : s ^ H * |(taylor s (Q * U ^ t - P * V ^ t)).coeff j| ≤ R * s ^ (t*μ) := by
    exact ((hq'.powMul hU t).sub (hp'.powMul hV t)).shorten hgap.le
      ((Nat.le_add_right _ D).trans hD) hs j
  have he := height_upper hs hL hR hu hv hB ha hA hF
  have hx := height_cancel hs hL hlu hlv
    ((mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ s^H)).trans he)
  refine hx.trans_eq ?_
  dsimp only [R]
  rw [mul_pow,mul_pow,Nat.mul_comm t (μ+1),pow_mul (4:ℤ)]
  ring

#print axioms power_bound
end E68.Normalize
