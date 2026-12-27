import FifthHit
/-! BD：A₀ 再乘一个独立的四次幂；短实弧中的整数根给原文四项。 -/
namespace Erdos1107.Flex
open Nat

lemma fourth_twist {j m H D A a t : ℕ} (hj : j%2=1) (ha : Avoid j m)
    (hal : Align j H m) (hc : (B j m).Coprime D)
    (he : m ≡ A+w j m*F j*H*D^6 [MOD B j m]) (hA : 0<A)
    (ht : out A (B j m) ∣ t) : Full 3 (H^5*(A*a^4)*t^3) := by
  rw [show H^5*(A*a^4)*t^3=H^5*A*t^3*a^4 by ring]
  exact full_mul (allowed_tail hj ha hal hc he hA ht)
    (full_of_le_full 3 _ (by decide : 3≤4) (full_pow _ 4))

lemma minus_one (D B : ℕ) (hd : D+1 ≡ 0 [MOD B]) :
    D^6 ≡ 1 [MOD B] := by
  have h2 : D^2 ≡ 1 [MOD B] := by
    have h : D^2 + (D+1) ≡ 1 + (D+1)*D [MOD B] :=
      (show D^2 + (D+1) = 1 + (D+1)*D by ring) ▸ ModEq.refl _
    have l := (hd.add_left (D^2)).symm.trans (h.trans ((hd.mul_right D).add_left 1))
    simpa using l
  rw [show D^6=(D^2)^3 by ring]
  simpa using h2.pow 3

theorem cloud_hit {j m H D l A a t : ℕ} (hj : j%2=1)
    (havoid : Avoid j m) (hal : Align j H m) (hc : (B j m).Coprime D)
    (hD1 : D+1 ≡ 0 [MOD B j m])
    (hH : 0<H) (hD : 0<D) (hk : 40≤H*D)
    (hl : Test j (H*D) l) (hx : ∀ v, l<v → ¬Test j (H*D) v)
    (he : m ≡ A+w j m*F j*H [MOD B j m]) (hA : 0<A)
    (ha : 0<a) (ha1 : a ≡ 1 [MOD B j m])
    (ht : 0<t) (hq : out A (B j m) ∣ t) (hb : t ≡ 1 [MOD B j m])
    (hit : m ≡ A*a^4*t^3 [MOD D^5])
    (lower : A*a^4*t^3 + base j m H D (l+1) ≤ m)
    (upper : m ≤ A*a^4*t^3 + base j m H D (l+1)+B j m*D^5*(H*D/20)) :
    PositiveFour (H^5*m) := by
  have hd6 := minus_one _ _ hD1
  have h0 : m ≡ A+w j m*F j*H*D^6 [MOD B j m] :=
    he.trans (by simpa using ((hd6.mul_left (w j m*F j*H)).symm.add_left A))
  have he' : m ≡ A*a^4+w j m*F j*H*D^6 [MOD B j m] := by
    have e : A ≡ A*a^4 [MOD B j m] := by simpa using ((ha1.pow 4).mul_left A).symm
    exact h0.trans (e.add_right _)
  have hf := fourth_twist (a:=a) hj havoid hal hc h0 hA hq
  have eq := two_moduli (l:=l) hc he' hb hit
  obtain ⟨z,hz⟩ := (modEq_iff_dvd' lower).mp eq
  have bp : 0 < B j m*D^5 := Nat.mul_pos (Bpos (by omega) m) (Nat.pow_pos hD)
  have hs := Nat.le_of_mul_le_mul_left (show B j m*D^5*z ≤ B j m*D^5*(H*D/20)
    by omega) bp
  have hv : l<l+1+z := by omega
  obtain ⟨h1,h2⟩ := arc_bounds (Nat.mul_pos hH hD) hl hv (by omega)
  apply assemble hj havoid hH (Nat.mul_pos hA (Nat.pow_pos ha)) ht hf (hx _ hv) h1 h2
  change m = A*a^4*t^3 + base j m H D (l+1+z)
  rw [base_step]
  omega

#print axioms fourth_twist
#print axioms minus_one
#print axioms cloud_hit
end Erdos1107.Flex
