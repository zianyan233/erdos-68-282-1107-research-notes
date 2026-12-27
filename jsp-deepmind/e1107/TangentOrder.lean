import ConicCore
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.IntervalCases

/-! 反复取平面三次曲线切线第三交点；三次返回的整式检验。 -/
namespace Erdos1107.Moving
section
variable {R : Type*} [CommRing R]

def A (x y : R) := -x*(x+2*y)^3
def B (x y : R) := y*(2*x+y)^3
def J (x y : R) :=
  let a := A x y
  let b := B x y
  (x+2*y)*(a+2*b)*(A a b+2*B a b) +
    (2*x+y)*(2*a+b)*(2*A a b+B a b)

theorem step (h u z C m : R) (e : C*u^3-h^3=m*z^3) :
    let h' := -h*(h^3+2*m*z^3)
    let u' := u*(m*z^3-h^3)
    let z' := z*(2*h^3+m*z^3)
    C*u'^3-h'^3=m*z'^3 ∧ C*u^2*u'-h^2*h'=m*z^2*z' ∧
    h'^3=A (h^3) (m*z^3) ∧ m*z'^3=B (h^3) (m*z^3) := by
  dsimp [A,B]
  refine ⟨?_,?_,by ring,by ring⟩
  · linear_combination (m*z^3-h^3)^3*e
  · linear_combination (m*z^3-h^3)*e

theorem homogeneous (x y t : R) : J (x*t) (y*t) = J x y*t^21 := by
  have ha (u v s : R) : A (u*s) (v*s)=A u v*s^4 := by unfold A;ring
  have hb (u v s : R) : B (u*s) (v*s)=B u v*s^4 := by unfold B;ring
  unfold J
  simp only [ha,hb]
  ring

end

private theorem congrA {x y u v m : ℤ} (h : x ≡ u [ZMOD m]) (k : y ≡ v [ZMOD m]) :
    A x y ≡ A u v [ZMOD m] := h.neg.mul ((h.add ((Int.ModEq.refl 2).mul k)).pow 3)
private theorem congrB {x y u v m : ℤ} (h : x ≡ u [ZMOD m]) (k : y ≡ v [ZMOD m]) :
    B x y ≡ B u v [ZMOD m] := k.mul ((((Int.ModEq.refl 2).mul h).add k).pow 3)

theorem congrJ {x y u v m : ℤ} (h : x ≡ u [ZMOD m]) (k : y ≡ v [ZMOD m]) :
    J x y ≡ J u v [ZMOD m] := by
  have h1 := congrA h k
  have k1 := congrB h k
  have h2 := congrA h1 k1
  have k2 := congrB h1 k1
  have c := Int.ModEq.refl (n:=m) 2
  exact (((h.add (c.mul k)).mul (h1.add (c.mul k1))).mul (h2.add (c.mul k2))).add
    ((((c.mul h).add k).mul ((c.mul h1).add k1)).mul ((c.mul h2).add k2))

private theorem six {x : ℤ} (h : x.natAbs ∣ 9) :
    x= -9 ∨ x= -3 ∨ x= -1 ∨ x=1 ∨ x=3 ∨ x=9 := by
  have h1 : x.natAbs ≤ 9 := Nat.le_of_dvd (by decide) h
  have hv : x.natAbs=1 ∨ x.natAbs=3 ∨ x.natAbs=9 := by
    generalize x.natAbs=n at *
    interval_cases n <;> revert h <;> decide
  omega

set_option maxRecDepth 4096 in
theorem three_return {x y : ℤ} (hc : x.natAbs.Coprime y.natAbs)
    (hz : J x y = 0) : x+y=0 := by
  have ha : x ∣ 9*y^21 := by
    have e : x ≡ 0 [ZMOD x] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
    have h := congrJ e (Int.ModEq.refl y)
    rw [hz,show J 0 y = 9*y^21 by unfold J;dsimp [A,B];ring] at h
    exact h.dvd_iff.mp (dvd_zero _)
  have hb : y ∣ 9*x^21 := by
    have e : y ≡ 0 [ZMOD y] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
    have h := congrJ (Int.ModEq.refl x) e
    rw [hz,show J x 0 = 9*x^21 by unfold J;dsimp [A,B];ring] at h
    exact h.dvd_iff.mp (dvd_zero _)
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_pow] at ha hb
  have h1 := six ((hc.pow_right 21).dvd_of_dvd_mul_right ha)
  have h2 := six ((hc.symm.pow_right 21).dvd_of_dvd_mul_right hb)
  rcases h1 with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases h2 with rfl|rfl|rfl|rfl|rfl|rfl <;>
    revert hz <;> decide +kernel

#print axioms step
#print axioms homogeneous
#print axioms congrJ
#print axioms three_return
end Erdos1107.Moving
