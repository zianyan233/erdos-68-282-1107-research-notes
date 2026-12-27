import BridgeK
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Polynomial.FieldDivision
namespace E68.Prism
open E68.Bridge E68.Coupled Polynomial
noncomputable section
set_option maxHeartbeats 1600000
abbrev V := Poly × Poly
def D (x : Poly) := X*derivative x
def cap (r : ℕ) (x : V) := x.1.natDegree ≤ r ∧ x.2.natDegree ≤ r
def dot (x y : V) := x.1*y.1+x.2*y.2
def det (x y : V) := x.1*y.2-x.2*y.1

theorem Ddeg (x : Poly) : (D x).natDegree ≤ x.natDegree := by
  by_cases hz : x.natDegree = 0
  · simp only [D,derivative_eq_zero.mpr hz,mul_zero,natDegree_zero,hz,le_refl]
  · apply natDegree_mul_le.trans;rw [natDegree_X,natDegree_derivative];omega

theorem Dadd (x y : Poly) : D (x+y) = D x+D y := by simp [D,mul_add]
theorem Dsub (x y : Poly) : D (x-y) = D x-D y := by simp [D,mul_sub]
theorem Dmul (x y : Poly) : D (x*y) = D x*y+x*D y := by rw [D,D,D,derivative_mul];ring
theorem Dpow (n : ℕ) : D (X^n) = C (n:ℚ) * X^n := by
  cases n with
  | zero => simp [D]
  | succ n => rw [D,derivative_X_pow,pow_succ];simp only [Nat.add_sub_cancel];ring

theorem rawNZ (N h : ℕ) : eval 0 (raw N h) ≠ 0 := by
  intro he;have hx := raw_zero N h
  rw [he,mul_zero] at hx
  exact (show (0:ℚ) < (N+h).factorial by positivity).ne hx

theorem clean (N h : ℕ) : IsCoprime (raw N h) (D (raw N h)) := by
  induction h with
  | zero => rw [raw]; exact isCoprime_one_left
  | succ h ih =>
    have hX : IsCoprime (raw N (h+1)) X := by
      apply IsCoprime.symm
      apply (irreducible_X.isCoprime_or_dvd _).resolve_right
      rw [X_dvd_iff,coeff_zero_eq_eval_zero]
      exact rawNZ _ _
    have hm : IsCoprime (raw N (h+1)) (raw N h) := by
      rw [raw,sub_eq_add_neg]
      exact ih.symm.neg_left.mul_add_right_left _
    rw [D,raw_der]
    apply hX.mul_right
    rw [isCoprime_mul_unit_left_right (IsUnit.neg (isUnit_C.mpr (isUnit_iff_ne_zero.mpr
      (by positivity : (h:ℚ)+1 ≠ 0))))]
    exact hm

def flip (x : Poly) := x.comp (-X)
theorem flip_zero (x : Poly) : eval 0 (flip x) = eval 0 x := by simp [flip,eval_comp]
theorem flip_D (x : Poly) : D (flip x) = flip (D x) := by
  rw [D,flip,derivative_comp,derivative_neg,derivative_X,flip,D,mul_comp,X_comp];ring
theorem flip_deg (x : Poly) : (flip x).natDegree = x.natDegree := by
  rw [flip,natDegree_comp,natDegree_neg,natDegree_X,mul_one]
theorem flip_clean (N h : ℕ) : IsCoprime (flip (raw N h)) (D (flip (raw N h))) := by
  rw [flip_D]
  obtain ⟨a,b,e⟩ := clean N h
  use flip a,flip b
  unfold flip
  rw [←mul_comp,←mul_comp,←add_comp,e,one_comp]

theorem apart {f : Poly} (hf : IsCoprime f (D f)) (g : Poly)
    {r : ℕ} (hr : r < f.natDegree) {x : V} (hx : cap r x) (hne : x ≠ 0) :
    dot x (f,D f+g*f) ≠ 0 := by
  intro h
  have h₀ : f ≠ 0 := fun h₀ => by simp [h₀] at hr
  have hd : f ∣ x.2 * (D f+g*f) := by
    refine ⟨-x.1,?_⟩
    dsimp only [dot] at h; linear_combination h
  have h₂ := (hf.add_mul_right_right g).dvd_of_dvd_mul_right hd
  have hz : x.2 = 0 := by
    by_contra he
    exact (natDegree_le_of_dvd h₂ he).not_gt (hx.2.trans_lt hr)
  simp only [dot,hz,zero_mul,add_zero,mul_eq_zero,h₀,or_false] at h
  exact hne (Prod.ext h hz)

end
#print axioms clean
#print axioms apart
end E68.Prism
