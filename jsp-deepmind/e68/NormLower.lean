import NormJet
import Mathlib.Algebra.Order.Ring.Abs

namespace E68.Normalize
open Polynomial
set_option maxHeartbeats 825000

theorem dvle {m n : ℤ} (hn : n ≠ 0) (h : m ∣ n) : |m| ≤ |n| := by
  obtain ⟨k,rfl⟩ := h
  have hk := right_ne_zero_of_mul hn
  rw [abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg m) (by have := abs_pos.mpr hk; omega)

theorem jet_abs {a b u v A B : ℤ} {t J : ℕ}
    (hA : u ^ (t - J) ∣ A) (hB : v ^ (t - J) ∣ B)
    (hne : a * v ^ t * A ≠ b * u ^ t * B) :
    (|u| * |v|) ^ (t - J) ≤ |a * v ^ t - b * u ^ t| * |A| + |b| * |u| ^ t * |A - B| := by
  have h1 : (u * v) ^ (t-J) ∣ a * v ^ t * A := by
    rw [mul_pow,mul_comm (u ^ _)]
    exact mul_dvd_mul (dvd_mul_of_dvd_right (pow_dvd_pow v (Nat.sub_le t J)) a) hA
  have h2 : (u * v) ^ (t-J) ∣ b * u ^ t * B := by
    rw [mul_pow]
    exact mul_dvd_mul (dvd_mul_of_dvd_right (pow_dvd_pow u (Nat.sub_le t J)) b) hB
  have h := dvle (sub_ne_zero.mpr hne) (dvd_sub h1 h2)
  rw [abs_pow,abs_mul] at h
  refine h.trans ?_
  rw [show a * v ^ t * A - b * u ^ t * B =
      (a * v ^ t - b * u ^ t) * A + b * u ^ t * (A - B) by ring]
  exact (abs_add_le _ _).trans (by rw [abs_mul,abs_mul,abs_mul,abs_pow])

theorem lower {U V Q P : ℤ[X]} {μ t D H : ℕ} {s : ℤ}
    (h0 : U.coeff 0 = 0) (h1 : V.coeff 0 ≠ 0)
    (hu : U.eval s ≠ 0) (hv : V.eval s ≠ 0)
    (hdu : U.natDegree = μ) (hdv : V.natDegree = μ)
    (hp : P ≠ 0) (hd : P.natDegree ≤ D) (ht : D < t)
    (hgap : (Q * U ^ t - P * V ^ t).natDegree + H < t * μ)
    (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    let J := 2 * μ + D - H
    let u := U.eval s
    let v := V.eval s
    ∃ j ≤ J, (|u| * |v|) ^ (t - J) ≤
      |a * v ^ t - b * u ^ t| * |(taylor s (Q * U ^ t)).coeff j| +
      |b| * |u| ^ t * |(taylor s (Q * U ^ t - P * V ^ t)).coeff j| := by
  have hu0 : U ≠ 0 := by rintro rfl;exact hu eval_zero
  have hv0 : V ≠ 0 := by rintro rfl;exact hv eval_zero
  have hdeg : (P * V ^ t).natDegree ≤ t * μ + D := by
    rw [natDegree_mul hp (pow_ne_zero _ hv0),natDegree_pow,hdv];omega
  obtain ⟨W,he,hw,hdw⟩ := wr_small (dvd_mul_left (U ^ t) Q) (dvd_mul_left (V ^ t) P)
    hu0 hv0 hdu hdv (gap_ne h0 h1 hp (hd.trans_lt ht)) (mul_ne_zero hp (pow_ne_zero _ hv0))
    hdeg hgap
  have heval : ((U * V) ^ (t - 1)).eval s ≠ 0 := by
    rw [eval_pow,eval_mul];exact pow_ne_zero _ (mul_ne_zero hu hv)
  obtain ⟨j,hj,hne⟩ := jet_nonzero (a := a * V.eval s ^ t) heval
    (mul_ne_zero hb (pow_ne_zero t hu)) hw he hdw
  refine ⟨j,hj,?_⟩
  rw [map_sub,coeff_sub]
  exact jet_abs (jet_int s hj) (jet_int s hj) hne

#print axioms jet_abs
#print axioms lower
end E68.Normalize
