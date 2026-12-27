import MarkoffStep
import Mathlib.Algebra.Order.Ring.Abs
/-! 七分之二十七的边界（即 K<7/27），无实数近似。 -/
namespace Erdos1107.Descent

theorem amgm {a b c : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27*a*b*c ≤ (a+b+c)^3 := by
  have hi : 4*((a+b+c)^3-27*a*b*c) =
      (2*a-b-c)^2*(a+4*b+4*c)+27*a*(b-c)^2 := by ring
  have h0 : 0 ≤ (2*a-b-c)^2*(a+4*b+4*c)+27*a*(b-c)^2 := by positivity
  linarith only [hi,h0]

theorem energy {H A B C : ℤ} (hH : 0 ≤ H) :
    9*H*(|A|+|B|+|C|)^2-2*(|A|+|B|+|C|)^3 ≤ 27*form H A B C := by
  have h1 := amgm (abs_nonneg A) (abs_nonneg B) (abs_nonneg C)
  have h2 : (|A|+|B|+|C|)^2 ≤ 3*(A^2+B^2+C^2) := by
    nlinarith only [sq_nonneg (|A|-|B|),sq_nonneg (|A|-|C|),sq_nonneg (|B|-|C|),
      sq_abs A,sq_abs B,sq_abs C]
  have h3 := neg_le_abs (A*B*C)
  rw [abs_mul,abs_mul] at h3
  unfold form
  linarith only [h1,h3,mul_le_mul_of_nonneg_left h2 hH]

theorem positive_cone {H A B C : ℤ} (hH : 0 < H) (ha : tight H A) (hb : tight H B)
    (hc : tight H C) (hf : 27*form H A B C < 7*H^3) :
    |A|+|B|+|C| < H := by
  let t := |A|+|B|+|C|
  have hu : t ≤ 3*H := by
    unfold t
    linarith only [abs_lt.mpr ⟨ha.1,ha.2.1⟩,abs_lt.mpr ⟨hb.1,hb.2.1⟩,
      abs_lt.mpr ⟨hc.1,hc.2.1⟩]
  by_contra! he
  change H ≤ t at he
  have ht : 0 ≤ t := hH.le.trans he
  have h : 0 ≤ 7*H^2+7*H*t-2*t^2 := by
    nlinarith only [sq_nonneg H,mul_nonneg hH.le ht,mul_le_mul_of_nonneg_right hu ht]
  have h1 : 7*H^3 ≤ 9*H*t^2-2*t^3 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr he) h]
  exact (not_le.mpr hf) (h1.trans (energy hH.le))

#print axioms amgm
#print axioms energy
#print axioms positive_cone
end Erdos1107.Descent
