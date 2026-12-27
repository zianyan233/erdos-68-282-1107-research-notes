import SplitAssemble
import Mathlib.Data.Nat.Log
/-! 固定幂增益：分裂模的指数可以直接消去。 -/
set_option exponentiation.threshold 800
namespace Erdos1107.Split
open Nat Flex

lemma round_scale {p H X : ℕ} (hp : 1<p) (hH : 0<H) (hh : H ≤ X) :
    ∃ a : ℕ, X ≤ H*(p^a)^11 ∧ H*(p^a)^11 ≤ p^11*X := by
  let b := Nat.log (p^11) (X/H)
  have h1 : 1 ≤ X/H := (Nat.le_div_iff_mul_le hH).mpr (by simpa)
  have hl := Nat.pow_log_le_self (p^11) (show X/H≠0 by omega)
  have hu := Nat.lt_pow_succ_log_self (Nat.one_lt_pow (by decide : 11≠0) hp) (X/H)
  change (p^11)^b≤_ at hl
  change _ < (p^11)^(b+1) at hu
  refine ⟨b+1,?_,?_⟩
  · rw [← pow_mul,mul_comm (b+1),pow_mul,Nat.mul_comm H]
    exact ((Nat.div_lt_iff_lt_mul hH).mp hu).le
  · rw [← pow_mul,mul_comm (b+1),pow_mul,_root_.pow_succ]
    calc
      _ = p^11*((p^11)^b*H) := by ring
      _ ≤ p^11*X := Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le hH).mp hl)

lemma power_bound {A R H u p d : ℕ} (hH : 0<H)
    (h : H*d^11 ≤ p^11*(A*u^2))
    (hb : 10^770 * p^396 * R^66 * A^25 * u^39 ≤ H^25) :
    10^70 * R^6 * H * d^36 ≤ A*u^3 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 11≠0)).mp
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<H^25)
  calc
    _ = 10^770*R^66*(H*d^11)^36 := by ring
    _ ≤ 10^770*R^66*(p^11*(A*u^2))^36 := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left h _)
    _ = (10^770 * p^396 * R^66 * A^25 * u^39)*(A*u^3)^11 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hb

theorem split_power {A R H u p : ℕ} (hp : PrimeChoice p)
    (hc : (A*u*R).Coprime 30) (hpR : (u*R).Coprime p)
    (hA : 0<A) (hu : 0<u) (hR : 0<R) (ha : covers A H R)
    (hb : 10^770 * p^396 * R^66 * A^25 * u^39 ≤ H^25)
    (hh : H ≤ A*u^2 ∨ 10^70*R^6*H ≤ A*u^3) :
    PositiveFour (H^5*A*u^3) := by
  have hH : 0<H := by
    have pp := hp.prime.pos
    have := lt_of_lt_of_le (by positivity) hb
    by_contra! h
    rw [show H=0 by omega,zero_pow (by decide : 25≠0)] at this
    omega
  by_cases h : H ≤ A*u^2
  · obtain ⟨a,h0,h1⟩ := round_scale hp.prime.one_lt hH h
    exact split_positive hp ⟨a,rfl⟩ hc hpR hA hu hR ha h0 (power_bound hH h1 hb)
  exact split_positive (d:=1) hp ⟨0,by simp⟩ hc hpR hA hu hR ha
    (by simpa using le_of_not_ge h) (by simpa using hh.resolve_left h)

theorem split_original {A H u p : ℕ} (hp : PrimeChoice p)
    (hc : (A*u).Coprime 30) (hpR : (A*u).Coprime p)
    (hA : 0<A) (hu : 0<u)
    (hb : 10^770 * p^396 * A^91 * u^39 ≤ H^25)
    (hh : H ≤ A*u^2 ∨ 10^70*A^5*H ≤ u^3) :
    SumOfRPowerful 3 (H^5*A*u^3) := by
  apply positive_goal
  apply split_power (R:=A) hp (hc.mul_left (hc.of_dvd_left (dvd_mul_right _ _)))
    (by rwa [mul_comm]) hA hu hA (fun _ _ h => Or.inl h)
  · rwa [show 10^770 * p^396 * A^66 * A^25 * u^39 =
        10^770 * p^396 * A^91 * u^39 by ring]
  · refine hh.imp_right (fun h => ?_)
    calc
      _ = A*(10^70*A^5*H) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h

#print axioms round_scale
#print axioms power_bound
#print axioms split_power
#print axioms split_original
end Erdos1107.Split
