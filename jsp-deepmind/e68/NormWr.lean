import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.Tactic.Ring

/-! Q4. 消去两个 t 次幂的显然因子后，剩余 Wronski 行列式次数很低。 -/
namespace E68.Normalize
open Polynomial
set_option maxHeartbeats 760000

theorem wr_ne {F B : ℤ[X]} (hf : F ≠ 0) (hb : B ≠ 0)
    (hd : F.natDegree < B.natDegree) : wronskian F B ≠ 0 := by
  intro h
  have he := congrArg leadingCoeff (sub_eq_zero.mp h)
  rw [leadingCoeff_mul,leadingCoeff_derivative,leadingCoeff_mul,leadingCoeff_derivative] at he
  have hz : F.leadingCoeff * B.leadingCoeff *
      ((B.natDegree:ℤ) - (F.natDegree:ℤ)) = 0 := by
    calc
      _ = F.leadingCoeff * (B.leadingCoeff * B.natDegree) -
          F.leadingCoeff * F.natDegree * B.leadingCoeff := by ring
      _ = 0 := sub_eq_zero.mpr he
  exact mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hf)
    (leadingCoeff_ne_zero.mpr hb)) (by omega) hz

theorem wr_factors {U V A B : ℤ[X]} {t : ℕ} (hu : U ^ t ∣ A) (hv : V ^ t ∣ B) :
    (U * V) ^ (t - 1) ∣ wronskian A B := by
  have ht := Nat.sub_le t 1
  rw [mul_pow,wronskian]
  exact dvd_sub
    (mul_dvd_mul ((pow_dvd_pow U ht).trans hu) (pow_sub_one_dvd_derivative_of_pow_dvd hv))
    (mul_dvd_mul (pow_sub_one_dvd_derivative_of_pow_dvd hu) ((pow_dvd_pow V ht).trans hv))

theorem wr_small {U V A B : ℤ[X]} {μ t D H : ℕ}
    (hu : U ^ t ∣ A) (hv : V ^ t ∣ B) (hu0 : U ≠ 0) (hv0 : V ≠ 0)
    (hdu : U.natDegree = μ) (hdv : V.natDegree = μ)
    (hne : A ≠ B) (hb : B ≠ 0)
    (hdeg : B.natDegree ≤ t * μ + D)
    (hgap : (A - B).natDegree + H < t * μ) :
    ∃ W : ℤ[X], wronskian A B = (U * V) ^ (t - 1) * W ∧
      W ≠ 0 ∧ W.natDegree < 2 * μ + D - H := by
  have hbl := natDegree_le_of_dvd hv hb
  rw [natDegree_pow,hdv] at hbl
  have hw := wr_ne (sub_ne_zero.mpr hne) hb (by omega)
  have he : wronskian (A-B) B = wronskian A B := by
    rw [wronskian,wronskian,map_sub];ring
  have hle := natDegree_wronskian_lt_add hw
  rw [he] at hw hle
  obtain ⟨W,hw'⟩ := wr_factors hu hv
  rw [hw'] at hw hle
  have hW : W ≠ 0 := right_ne_zero_of_mul hw
  refine ⟨W,hw',hW,?_⟩
  rw [natDegree_mul (pow_ne_zero _ (mul_ne_zero hu0 hv0)) hW,natDegree_pow,
      natDegree_mul hu0 hv0,hdu,hdv,Nat.mul_add] at hle
  have ht : 0 < t := Nat.pos_of_mul_pos_right (by omega : 0 < t * μ)
  have htm : (t - 1)*μ + μ = t*μ := by
    rw [← Nat.succ_mul, show (t - 1).succ = t by omega]
  omega

theorem gap_ne {U V Q P : ℤ[X]} {t : ℕ}
    (h0 : U.coeff 0 = 0) (h1 : V.coeff 0 ≠ 0)
    (hp : P ≠ 0) (hd : P.natDegree < t) :
    Q * U ^ t ≠ P * V ^ t := by
  intro he
  have hx : X ^ t ∣ Q * U ^ t :=
    dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (X_dvd_iff.mpr h0) t) _
  rw [he,mul_comm] at hx
  have hdv : ¬ X ∣ V ^ t := fun he =>
    h1 (X_dvd_iff.mp (prime_X.dvd_of_dvd_pow he))
  have h := natDegree_le_of_dvd (prime_X.pow_dvd_of_dvd_mul_left t hdv hx) hp
  rw [natDegree_X_pow] at h
  omega

#print axioms wr_ne
#print axioms wr_small
#print axioms gap_ne
end E68.Normalize
