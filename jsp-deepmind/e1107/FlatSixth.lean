import FlatWindow

/-! mH⁶：允许 H 的任意素因数，去掉对 m 的同余要求。 -/
namespace Erdos1107.Flex.Flat
open Nat Filter
set_option exponentiation.threshold 1000
set_option maxRecDepth 4096

lemma pay {m : ℕ} (hm : 0<m)
    (hs : (10^123*25^3)^2*(6^6)^(6^6) ≤ m)
    {q : ℕ} (hq : q≤25*6^m.primeFactors.card) : 10^123*q^3≤m := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  calc
    _ ≤ (10^123*(25*6^m.primeFactors.card)^3)^2 :=
       Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _)) _
    _ = (10^123*25^3)^2*(6^6)^m.primeFactors.card := by
      rw [mul_pow 25,←mul_assoc,mul_pow,←pow_mul,←pow_mul,mul_comm m.primeFactors.card,
        pow_mul 6]
    _ ≤ (10^123*25^3)^2*((6^6)^(6^6)*m) :=
      Nat.mul_le_mul_left _ (omega_bound (by decide : 1≤6^6) hm)
    _ ≤ m^2 := by rw [←mul_assoc,pow_two m];exact Nat.mul_le_mul_right m hs

theorem sixth_flat {m H : ℕ} (hm : 0<m)
    (hs : (10^123*25^3)^2*(6^6)^(6^6) ≤ m)
    (hH : 10^581*m^6≤H) : PositiveFour (m*H^6) := by
  obtain ⟨q,hq,hu,hq',hv⟩ := small_sign hm
  have hb := pay hm hs hu
  have h0 : 0<H := lt_of_lt_of_le (by positivity) hH
  have hc : Clause q (m*H) H := by
    intro _ _
    refine ⟨hq',?_⟩
    intro p hp hd he
    exact Or.inl ((hp.dvd_mul.mp he).resolve_left (hv p hp hd))
  rw [show m*H^6=H^5*(m*H) by ring]
  apply flat_window h0 hq hc (Nat.mul_le_mul_right H hb)
  have h3 : q^3 ≤ m := (Nat.le_mul_of_pos_left _ (by decide : 0<10^123)).trans hb
  calc
    _ = 10^581*((q^3)^4*m^2)*H^2 := by ring
    _ ≤ 10^581*(m^4*m^2)*H^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left h3 _)))
    _ = 10^581*m^6*H^2 := by ring
    _ ≤ H*H^2 := Nat.mul_le_mul_right _ hH
    _ = _ := by ring

theorem all_sixth : ∀ᶠ m : ℕ in atTop, ∀ H : ℕ, 10^581*m^6 ≤ H →
    SumOfRPowerful 3 (m*H^6) := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop ((10^123*25^3)^2*(6^6)^(6^6))] with m hm hs H hH
  exact positive_goal (sixth_flat hm hs hH)

#print axioms pay
#print axioms sixth_flat
#print axioms all_sixth
end Erdos1107.Flex.Flat
