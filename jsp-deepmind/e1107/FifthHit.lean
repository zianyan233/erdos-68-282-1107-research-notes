import FreeFifth

/-! AO：任意与小模互素的移动 D，一次区间与模 D^5 的命中给四个正项。 -/
namespace Erdos1107.Flex
open Nat

lemma allowed_tail {j m H D A t : ℕ} (hj : j%2=1) (ha : Avoid j m)
    (hal : Align j H m) (hc : (B j m).Coprime D)
    (he : m ≡ A+w j m*F j*H*D^6 [MOD B j m]) (hA : 0<A)
    (ht : out A (B j m) ∣ t) : Full 3 (H^5*A*t^3) := by
  have nc (p : ℕ) (hp : p.Prime) (hb : p ∣ B j m) (hd : p ∣ D) : False :=
    hp.ne_one ((hc.of_dvd_left hb).eq_one_of_dvd hd)
  have hsh := shared hj ha hal (nc _ prime_two ((by decide : 2∣8).trans (Bd8 hj m)))
    (fun p hp hb hd => False.elim (nc p hp hb hd)) he
  intro p hp
  obtain ⟨hp,hpd,_⟩ := mem_primeFactors.mp hp
  have fromH (h : p ∣ H) : p^3 ∣ H^5*A*t^3 := by
    have hpH := dvd_trans (pow_dvd_pow_of_dvd h 3) (Nat.pow_dvd_pow H (by decide : 3≤5))
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpH _) _
  have fromT (h : p ∣ t) : p^3 ∣ H^5*A*t^3 :=
    dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h _) _
  rcases hp.dvd_mul.mp hpd with h|h
  · rcases hp.dvd_mul.mp h with h|h
    · exact fromH (hp.dvd_of_dvd_pow h)
    by_cases hb : p ∣ B j m
    · rcases hsh p hp hb h with h|⟨_,h⟩
      · exact fromH h
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
    · exact fromT ((in_out hp hA h hb).trans ht)
  · exact fromT (hp.dvd_of_dvd_pow h)

lemma two_moduli {j m H D l A t : ℕ}
    (hc : (B j m).Coprime D)
    (he : m ≡ A+w j m*F j*H*D^6 [MOD B j m])
    (ht : t ≡ 1 [MOD B j m]) (hit : m ≡ A*t^3 [MOD D^5]) :
    A*t^3 + base j m H D (l+1) ≡ m [MOD B j m*D^5] := by
  apply (modEq_and_modEq_iff_modEq_mul (hc.pow_right 5)).mp
  constructor
  · have eq : A*t^3 ≡ A [MOD B j m] := by simpa using (ht.pow 3).mul_left A
    exact (eq.add (base_mod j m H D (l+1))).trans he.symm
  · have hh : base j m H D (l+1) ≡ 0 [MOD D^5] :=
      modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    exact (show A*t^3+base j m H D (l+1) ≡ A*t^3 [MOD D^5] by
      simpa only [add_zero] using hh.add_left (A*t^3)).trans hit.symm

theorem moving_hit {j m H D l A t : ℕ} (hj : j%2=1)
    (ha : Avoid j m) (hal : Align j H m) (hc : (B j m).Coprime D)
    (hH : 0<H) (hD : 0<D) (hk : 40≤H*D)
    (hl : Test j (H*D) l) (hx : ∀ v, l<v → ¬Test j (H*D) v)
    (he : m ≡ A+w j m*F j*H*D^6 [MOD B j m]) (hA : 0<A)
    (ht : 0<t) (hq : out A (B j m) ∣ t) (hb : t ≡ 1 [MOD B j m])
    (hit : m ≡ A*t^3 [MOD D^5])
    (lower : A*t^3+base j m H D (l+1) ≤ m)
    (upper : m ≤ A*t^3+base j m H D (l+1)+B j m*D^5*(H*D/40)) :
    PositiveFour (H^5*m) := by
  have hf := allowed_tail hj ha hal hc he hA hq
  have eq := two_moduli (l:=l) hc he hb hit
  obtain ⟨z,hz⟩ := (modEq_iff_dvd' lower).mp eq
  have bp : 0 < B j m*D^5 := Nat.mul_pos (Bpos (by omega) m) (Nat.pow_pos hD)
  have hs := Nat.le_of_mul_le_mul_left (show B j m*D^5*z ≤ B j m*D^5*(H*D/40)
    by omega) bp
  have hv : l<l+1+z := by omega
  obtain ⟨h1,h2⟩ := arc_bounds (Nat.mul_pos hH hD) hl hv (by omega)
  apply assemble hj ha hH hA ht hf (hx _ hv) h1 h2
  change m = A*t^3 + base j m H D (l+1+z)
  rw [base_step]
  omega

#print axioms allowed_tail
#print axioms two_moduli
#print axioms moving_hit
end Erdos1107.Flex
