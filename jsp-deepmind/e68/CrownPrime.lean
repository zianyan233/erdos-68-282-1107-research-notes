import Mathlib.Data.Nat.Prime.Factorial
import CrownBad
namespace E68.Crown
open Finset E68.Hyper
noncomputable section
set_option maxHeartbeats 1400000

variable {p : ℕ} [hp : Fact p.Prime]
theorem exact_div {A D : ℕ} (hd : D ≠ 0) (ha : ¬ p ∣ A) :
    multiplicity p ((A:ℚ)*(D:ℚ)⁻¹).den = multiplicity p D := by
  have he := Rat.den_mul_den_eq_den_mul_gcd (A:ℚ) (D:ℚ)⁻¹
  simp [Rat.num_inv,Rat.den_inv,hd,Int.sign_eq_one_of_pos (show (0:ℤ)<D by omega)] at he
  have hn : ¬ p ∣ Nat.gcd A D := fun h => ha (h.trans (Nat.gcd_dvd_left _ _))
  have ht := congrArg (multiplicity p) he
  rw [Nat.multiplicity_mul (Rat.den_pos _).ne' (Nat.gcd_pos_of_pos_right A
    (Nat.pos_of_ne_zero hd)).ne', multiplicity_eq_zero_of_not_dvd hn,add_zero] at ht
  exact ht.symm

theorem asc {i : ℕ} : (↑((p+1).ascFactorial i):ZMod p) = (i.factorial:ZMod p) := by
  rw [←Nat.one_ascFactorial, Nat.ascFactorial_eq_prod_range,Nat.ascFactorial_eq_prod_range,
    Nat.cast_prod,Nat.cast_prod]
  apply prod_congr rfl
  intro t _
  simp

theorem prime_block {i : ℕ} (hi : i < p) (hp9 : 9 ≤ p) :
    multiplicity p (p+i).factorial = 1 := by
  have hn : ¬ p ∣ (p+1).ascFactorial i := by
    rw [←ZMod.natCast_eq_zero_iff,asc,ZMod.natCast_eq_zero_iff,hp.out.dvd_factorial]
    omega
  rw [←Nat.factorial_mul_ascFactorial p i,
    Nat.multiplicity_mul (Nat.factorial_ne_zero _)
        (by intro h;apply hn;rw [h];exact dvd_zero _),
    multiplicity_eq_zero_of_not_dvd hn,atPrime hp9,Nat.add_zero]

#print axioms exact_div
#print axioms prime_block
end
end E68.Crown
