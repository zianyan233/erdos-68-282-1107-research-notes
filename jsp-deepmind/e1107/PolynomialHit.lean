import PolynomialRoot

/-! 无须分裂素数。多项式模上任一指定区间命中，给原义正项。 -/
namespace Erdos1107.Flex.Horner
open Nat

theorem polynomial_hit {j m H A C u x y l s t : ℕ}
    (hm : m=A*u^3)
    (hj : j%2=1) (ha : Avoid j m) (hal : Align j H m)
    (hH : 0<H) (hk : 40 ≤ H*(y+1))
    (hl : Test j (H*(y+1)) l) (hx : ∀ v, l<v → ¬Test j (H*(y+1)) v)
    (hc : m ≡ C+w j m*F j*H [MOD B j m]) (hC : 0<C)
    (hs : s ≡ 1 [MOD B j m]) (hq : out C (B j m) ∣ s)
    (he : y+1+1 = A*C^2*(243*(B j m*out C (B j m))*x)^3)
    (ht : 0<t)
    (hit : t+s*(y+1)^5 ≡ u*root A C (B j m*out C (B j m)) x y
       [MOD (B j m*out C (B j m))*(y+1)^5])
    (lower : C*t^3+base j m H (y+1) (l+1) ≤ m)
    (upper : m ≤ C*t^3+base j m H (y+1) (l+1)+B j m*(y+1)^5*(H*(y+1)/20)) :
    PositiveFour (H^5*m) := by
  obtain ⟨h1,h2,h3⟩ := leaf he hit
  have hd := h3.of_dvd (dvd_mul_right (B j m) (out C (B j m)))
  have hp : (B j m).Coprime (y+1) :=
    ((Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (y+1))).of_dvd_right
      (modEq_zero_iff_dvd.mp hd)).symm
  apply cloud_hit (D:=y+1) (t:=t) (A:=C) (a:=1) hj ha hal hp hd hH (by omega) hk
    hl hx hc hC (by decide) (ModEq.refl _) ht
    ((h1.dvd_iff (dvd_mul_left _ _)).mpr hq) ((h1.of_dvd (dvd_mul_right _ _)).trans hs)
  · rw [hm]; simpa using h2
  · simpa using lower
  · simpa using upper

#print axioms polynomial_hit
end Erdos1107.Flex.Horner
