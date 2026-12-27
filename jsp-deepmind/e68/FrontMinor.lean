import NormAsym
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! R2 三列：两条独立的短关系迫使交叉比接近一个小分母有理数。 -/
namespace E68.Front
set_option maxHeartbeats 1100000

def dot (a b c : ℤ) (x y z : ℝ) : ℝ := a*x+b*y+c*z

theorem small_diff {a b x y H E : ℝ} (ha : |a| ≤ H) (hb : |b| ≤ H)
    (hx : |x| ≤ E) (hy : |y| ≤ E) : |a*x - b*y| ≤ 2*H*E := by
  have hn := (abs_nonneg _).trans ha
  have he := (abs_nonneg _).trans hx
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,two_mul,add_mul]
  gcongr

theorem int_minor {a b c d H : ℤ}
    (ha : |a| ≤ H) (hb : |b| ≤ H) (hc : |c| ≤ H) (hd : |d| ≤ H) :
    |a*b - c*d| ≤ 2*H^2 := by
  have hn := (abs_nonneg _).trans ha
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,two_mul,sq]
  gcongr

theorem two_rel {a b c d e f H : ℤ} {x y z E : ℝ}
    (ha : |a| ≤ H) (hc : |c| ≤ H) (hd : |d| ≤ H) (hf : |f| ≤ H)
    (hA : |dot a b c x y z| ≤ E) (hB : |dot d e f x y z| ≤ E) :
    |((c*d-a*f:ℤ):ℝ)*x-((b*f-c*e:ℤ):ℝ)*y| ≤ 2*H*E ∧
    |((c*d-a*f:ℤ):ℝ)*z-((a*e-b*d:ℤ):ℝ)*y| ≤ 2*H*E := by
  constructor
  · have h := small_diff (a := (c:ℝ)) (b := (f:ℝ)) (H := H)
      (by exact_mod_cast hc) (by exact_mod_cast hf) hB hA
    refine le_trans (le_of_eq ?_) h
    congr 1
    rw [dot,dot]
    push_cast;ring
  · have h := small_diff (a := (d:ℝ)) (b := (a:ℝ)) (H := H)
      (by exact_mod_cast hd) (by exact_mod_cast ha) hA hB
    refine le_trans (le_of_eq ?_) h
    congr 1
    rw [dot,dot]
    push_cast;ring

theorem q_nonzero {p q r : ℤ} {x y z E : ℝ}
    (h1 : |(q:ℝ)*x-p*y| ≤ E) (h2 : |(q:ℝ)*z-r*y| ≤ E)
    (hy : 0 < y) (he : E < y) (hne : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) : q ≠ 0 := by
  intro h
  subst q
  simp only [Int.cast_zero,zero_mul,zero_sub,abs_neg,abs_mul,abs_of_pos hy] at h1 h2
  have hw (u : ℤ) (hu : u ≠ 0) : y ≤ |(u:ℝ)| *y := by
    have : 1 ≤ |u| := by have := abs_pos.mpr hu;omega
    exact le_mul_of_one_le_left hy.le (by exact_mod_cast this)
  rcases hne with hp|h0|hr
  · exact (not_le.mpr he) ((hw p hp).trans h1)
  · exact h0 rfl
  · exact (not_le.mpr he) ((hw r hr).trans h2)

theorem small_cross {p q r x y z H E : ℝ}
    (h1 : |q*x-p*y| ≤ 2*H*E) (h2 : |q*z-r*y| ≤ 2*H*E)
    (hp : |p| ≤ 2*H^2) (hq : |q| ≤ 2*H^2) (hh : 0 ≤ H) (he : 0 ≤ E) :
    |q^2*x*z - p*r*y^2| ≤ 4*H^3*E*(|z|+|y|) := by
  rw [show q^2*x*z - p*r*y^2 = (q*x-p*y)*(q*z)+p*y*(q*z-r*y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_mul]
  calc
    _ ≤ 2*H*E*(2*H^2*|z|) + 2*H^2*|y| *(2*H*E) := by gcongr
    _ = _ := by ring

#print axioms two_rel
#print axioms q_nonzero
#print axioms small_cross
end E68.Front
