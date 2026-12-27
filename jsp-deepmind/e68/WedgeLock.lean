import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace E68.Wedge
open Finset Matrix
set_option maxHeartbeats 1100000
variable {l m : ℕ} {d : ℕ} {a I X : ℤ}

theorem loss (hp : (d:ℤ)^m ∣ X*I) (ha : (d:ℤ) ∣ X-a^l) :
    (d:ℤ)^m ∣ (GCDMonoid.gcd (d:ℤ) a)^(l*m)*I := by
  have hh : GCDMonoid.gcd (d:ℤ) X ∣ (GCDMonoid.gcd (d:ℤ) a)^l := by
    apply dvd_trans _ gcd_pow_right_dvd_pow_gcd
    refine dvd_gcd (gcd_dvd_left _ _) ?_
    have h1 := (gcd_dvd_left (d:ℤ) X).trans ha
    simpa using dvd_sub (gcd_dvd_right (d:ℤ) X) h1
  apply dvd_trans (dvd_gcd (dvd_refl _) hp)
  apply dvd_trans (gcd_mul_dvd_mul_gcd _ _ _)
  rw [pow_mul]
  exact mul_dvd_mul (gcd_pow_left_dvd_pow_gcd.trans (pow_dvd_pow_of_dvd hh _))
    (gcd_dvd_right _ _)

theorem shadow (A : Matrix (Fin l) (Fin l) ℤ)
    (h : ∀ i j, (d:ℤ) ∣ A i j - if i=j then a else 0) :
    (d:ℤ) ∣ A.det - a^l := by
  let f : ℤ →+* ZMod d := Int.castRingHom _
  have he : A.map f = diagonal (fun _ => f a) := by
    ext i j
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr (h i j)
    simp only [Int.cast_sub,sub_eq_zero] at hh
    rw [map_apply,diagonal_apply]
    change (A i j : ZMod d) = _
    rw [hh]
    split <;> simp [f]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp
  change f (A.det - a^l) = 0
  rw [map_sub,map_pow,RingHom.map_det]
  change (A.map f).det - _ = 0
  rw [he,det_diagonal]
  simp

theorem lock (A : Matrix (Fin l) (Fin l) ℤ)
    (h : ∀ i j, (d:ℤ) ∣ A i j - if i=j then a else 0)
    (hp : (d:ℤ)^m ∣ A.det*I) :
    (d:ℤ)^m ∣ (GCDMonoid.gcd (d:ℤ) a)^(l*m)*I :=
  loss hp (shadow A h)

#print axioms loss
#print axioms shadow
#print axioms lock
end E68.Wedge
