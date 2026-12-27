import FrontMinor

namespace E68.Front
open Polynomial
set_option maxHeartbeats 1350000

def sep (u v C D : ℤ) (t : ℕ) :=
  ∀ a b : ℤ, b ≠ 0 → |b| ≤ C → C * |v| ^ t < D * |a * v ^ t - b * u ^ t|

theorem forbid {p q r B u v C D : ℤ} {t : ℕ} {x y z E : ℝ}
    (hs : sep u v C D t) (hd : 0 ≤ D) (hb : 0 < B) (hq : q ≠ 0)
    (hB : B * q^2 ≤ C) (hy : 0 < y)
    (hXZ : x*z*(v:ℝ)^t = B*(u:ℝ)^t*y^2)
    (hc : |(q:ℝ)^2*x*z - p*r*y^2| ≤ E)
    (hE : D * E ≤ C * y^2) : False := by
  have hpos : 0 < B*q^2 := by positivity
  have h := hs (p*r) (B*q^2) hpos.ne' (by rwa [abs_of_pos hpos])
  have hr : (C:ℝ) * |(v:ℝ)| ^ t <
      D * |(p:ℝ)*r*(v:ℝ)^t - B*(q:ℝ)^2*(u:ℝ)^t| := by exact_mod_cast h
  have he : |(p:ℝ)*r*(v:ℝ)^t - B*(q:ℝ)^2*(u:ℝ)^t| * y ^ 2 =
      |(q:ℝ)^2*x*z - p*r*y^2| * |(v:ℝ)| ^ t := by
    have hi : ((p:ℝ)*r*(v:ℝ)^t - B*(q:ℝ)^2*(u:ℝ)^t)*y^2 =
        -(((q:ℝ)^2*x*z - p*r*y^2)*(v:ℝ)^t) := by
      linear_combination (q:ℝ)^2 * hXZ
    calc
      _ = |((p:ℝ)*r*(v:ℝ)^t - B*(q:ℝ)^2*(u:ℝ)^t)*y^2| := by
        rw [abs_mul,abs_of_nonneg (sq_nonneg y)]
      _ = _ := by rw [hi,abs_neg,abs_mul,abs_pow]
  have hl := mul_lt_mul_of_pos_right hr (sq_pos_of_pos hy)
  rw [mul_assoc (D:ℝ),he] at hl
  have hd' : 0 ≤ (D:ℝ) := by exact_mod_cast hd
  apply (not_le.mpr hl)
  calc
    _ = D * |(q:ℝ)^2*x*z - p*r*y^2| * |(v:ℝ)| ^ t := by ring
    _ ≤ D * E * |(v:ℝ)| ^ t := by gcongr
    _ ≤ C * y^2 * |(v:ℝ)| ^ t := by gcongr
    _ = _ := by ring

theorem rank {a b c d e f H B u v C D : ℤ} {t : ℕ} {x y z E : ℝ}
    (hs : sep u v C D t) (hD : 0 ≤ D) (hB : 0 < B)
    (hy : 0 < y) (hXZ : x*z*(v:ℝ)^t = B*(u:ℝ)^t*y^2)
    (hh : 4*B*H^4 ≤ C)
    (he : 2*H*E < y)
    (hE : D * (4*(H:ℝ)^3*E*(|z|+|y|)) ≤ C * y^2)
    (ha : |a| ≤ H) (hb : |b| ≤ H) (hc : |c| ≤ H)
    (hd : |d| ≤ H) (hee : |e| ≤ H) (hf : |f| ≤ H)
    (hA : |dot a b c x y z| ≤ E) (hF : |dot d e f x y z| ≤ E) :
    b*f-c*e = 0 ∧ c*d-a*f = 0 ∧ a*e-b*d = 0 := by
  have hneH := (abs_nonneg _).trans ha
  have hneE := (abs_nonneg _).trans hA
  have hp := int_minor hb hf hc hee
  have hq := int_minor hc hd ha hf
  obtain ⟨h1,h2⟩ := two_rel ha hc hd hf hA hF
  by_contra! h
  have hqn := q_nonzero h1 h2 hy he (by tauto)
  have hsmall := small_cross h1 h2 (by exact_mod_cast hp) (by exact_mod_cast hq)
    (by exact_mod_cast hneH) hneE
  have hsz : B * (c*d-a*f)^2 ≤ C := by
    calc
      _ = B * |c*d-a*f| ^ 2 := by rw [sq_abs]
      _ ≤ B * (2*H^2)^2 := by gcongr
      _ = 4*B*H^4 := by ring
      _ ≤ C := hh
  exact forbid hs hD hB hqn hsz hy hXZ hsmall hE

#print axioms forbid
#print axioms rank
end E68.Front
