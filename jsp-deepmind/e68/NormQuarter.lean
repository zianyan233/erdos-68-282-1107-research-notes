import NormPower

namespace E68.Normalize
open Polynomial
set_option maxHeartbeats 1300000

theorem exponents {μ t : ℕ} (hm : 0 < μ) (ht : 300*μ^2 ≤ t) :
    ∃ D H : ℕ, D < t ∧ H ≤ D ∧ D+H ≤ 4*t/5 ∧
      D+H+1 < 100*μ*(D-H+1) ∧
      t ≤ 20 * (H-(t/4+1+2*μ*(2*μ+D-H))) := by
  let r := t / (100*μ)
  let D := 2*t/5
  let H := D-r
  have h1 : 100*μ*r ≤ t := Nat.mul_div_le _ _
  have h2 : t < 100*μ*(r+1) := by
    rw [mul_comm,add_mul,one_mul]
    exact Nat.lt_div_mul_add (by omega : 0 < 100*μ)
  have h3 : 100*r ≤ t := le_trans (Nat.mul_le_mul_right r (by omega)) h1
  have ht1 : 300 ≤ t := by have : 0 < μ^2 := (by positivity);omega
  have hr : r ≤ D := by dsimp only [D];omega
  have hd : D-H = r := by dsimp only [H];omega
  have hr' : 2*μ+D-H = 2*μ+r := by omega
  refine ⟨D,H,?_,Nat.sub_le _ _,?_,?_,?_⟩
  · dsimp only [D];omega
  · dsimp only [D,H];omega
  · rw [hd]; dsimp only [H,D];omega
  · rw [hr']
    have h4 : 100*(2*μ*(2*μ+r)) ≤ 4*t := by nlinarith only [h1,ht]
    dsimp only [H,D];omega

theorem quarter {U V : ℤ[X]} {μ T t : ℕ} {s L a b : ℤ}
    (h0 : U.coeff 0 = 0) (h1 : V.coeff 0 ≠ 0)
    (hdu : U.natDegree = μ) (hdv : V.natDegree = μ) (hμ : 0 < μ)
    (hU : len U ≤ T) (hV : len V ≤ T) (hT : 0 < T)
    (hL : 1 ≤ L) (hs : threshold μ (100*μ) T L ^ 20 < s)
    (hu : |U.eval s| ≤ L * s ^ μ) (hv : |V.eval s| ≤ L * s ^ μ)
    (hlu : s ^ μ ≤ L * |U.eval s|) (hlv : s ^ μ ≤ L * |V.eval s|)
    (ht : 300*μ^2 ≤ t) (hb : b ≠ 0) (hB : |b| ≤ s ^ (t/4+1)) :
    s ^ (t/4+1) * |V.eval s| ^ t < s ^ (4*t/5) * |a * V.eval s ^ t - b * U.eval s ^ t| := by
  obtain ⟨D,H,hD,hH,hJ,hc,hg⟩ := exponents hμ ht
  have hs0 : 1 ≤ s := by
    have := sq_nonneg (threshold μ (100*μ) T L ^ 10)
    rw [show 20 = 10*2 by decide, pow_mul] at hs;omega
  refine (separation (a := a) h0 h1 hdu hdv hμ hU hV hT hL hs hu hv hlu hlv hD hH hc hg hb hB).trans_le ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs0 hJ) (abs_nonneg _)

#print axioms exponents
#print axioms quarter
end E68.Normalize
