import CrownLead
namespace E68.Crown
open Finset E68.Hyper
noncomputable section
set_option maxHeartbeats 1600000
variable {p : ℕ} [hp : Fact p.Prime] {i k : ℕ}

theorem cut_div {A D : ℕ} (hd : D ≠ 0) (ha : p ∣ A) (hb : p ∣ D) :
    multiplicity p ((A:ℚ)*(D:ℚ)⁻¹).den < multiplicity p D := by
  have he := Rat.den_mul_den_eq_den_mul_gcd (A:ℚ) (D:ℚ)⁻¹
  simp [Rat.num_inv,Rat.den_inv,hd,Int.sign_eq_one_of_pos (show (0:ℤ)<D by omega)] at he
  have hg := (Nat.gcd_pos_of_pos_right A (Nat.pos_of_ne_zero hd)).ne'
  have ht := congrArg (multiplicity p) he
  rw [Nat.multiplicity_mul (Rat.den_pos _).ne' hg] at ht
  have hu := one_le_multiplicity_of_dvd hg (Nat.dvd_gcd ha hb)
  omega

theorem erased (hp9 : 9 ≤ p) (hi : i < p) (hk : 0 < k) (hz : Z p i k = 0) :
    multiplicity p (ridge p i k).den < k := by
  have ha : p ∣ top p i k := by
    rw [←ZMod.natCast_eq_zero_iff,digits hi,hz,mul_zero]
  have hb : p ∣ (p+i).factorial^k :=
    (Nat.dvd_factorial hp.out.pos (Nat.le_add_right _ _)).trans (dvd_pow_self _ hk.ne')
  have hh := cut_div (pow_ne_zero _ (Nat.factorial_ne_zero _)) ha hb
  rw [Nat.multiplicity_pow,prime_block hi hp9,mul_one] at hh
  rwa [ridge_eq]

theorem iff_Z (hp9 : 9 ≤ p) (hi : i < p) {y : ℚ} (hy : multiplicity p y.den < k) :
    multiplicity p (ridge p i k+y).den = k ↔ Z p i k ≠ 0 := by
  refine ⟨fun h hz => ?_,fun hz => survive hp9 hi hz hy⟩
  have h0 := erased hp9 hi (by omega) hz
  have h1 := multBound (p:=p) (Rat.add_den_dvd_lcm (ridge p i k) y)
  omega

#print axioms cut_div
#print axioms erased
#print axioms iff_Z
end
end E68.Crown
