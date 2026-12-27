import Local
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! BJ：余圆锥及其整参数化。a 只有两个符号，m=b+a。 -/
namespace Erdos1107.Conic
def Q (a b e f s r : ℤ) : ℤ :=
  3*e*s^2 - 3*e*(2*b*f-e)*s*r + b*(b+a)*(b-a)*f^3*r^2
def slope (a b e f s r : ℤ) : ℤ := 3*a*(2*e*s-b*(b+a)*f^2*r)
def base (a b e f s r : ℤ) : ℤ := a*Q a b e f s r + b*f*r*slope a b e f s r
def W (a b e f s r : ℤ) : ℤ := Q a b e f s r-f*r*slope a b e f s r
def X (a b e f s r : ℤ) : ℤ := base a b e f s r - s*slope a b e f s r
def Y (a b e f s r : ℤ) : ℤ := (e*r+s)*slope a b e f s r - base a b e f s r
def Z (a b e f s r : ℤ) : ℤ := base a b e f s r - e*r*slope a b e f s r

theorem residual (a b e f s r : ℤ) :
    let H := Q a b e f s r
    let C := slope a b e f s r
    let S := base a b e f s r
    3*e*(s*C)*(2*S-e*r*C-s*C) =
      b*(b+a)*f^2*(r*C)*(3*a*H+(b-a)*f*(r*C)) := by
  dsimp
  unfold base Q slope
  ring

theorem center (a b H T : ℤ) (ha : a=1 ∨ a= -1) :
    (a*H+b*T)^3 + b*(H-T)^3 - (b+a)*H^3 =
      b*(b+a)*T^2*(3*a*H+(b-a)*T) := by
  rcases ha with rfl|rfl <;> ring

theorem restore (a b e f K V H : ℤ) (ha : a=1 ∨ a= -1)
    (hc : 3*e*V*(2*(a*H+b*(f*K))-e*K-V)=
      b*(b+a)*f^2*K*(3*a*H+(b-a)*f*K)) :
    let S := a*H+b*(f*K)
    (S-V)^3+(e*K+V-S)^3+(S-e*K)^3+b*(H-f*K)^3=(b+a)*H^3 := by
  dsimp
  linear_combination center a b H (f*K) ha - K*hc

theorem parametrization (a b e f s r : ℤ) (ha : a=1 ∨ a= -1) :
    (X a b e f s r)^3+(Y a b e f s r)^3+(Z a b e f s r)^3+
      b*(W a b e f s r)^3=(b+a)*(Q a b e f s r)^3 := by
  let C := slope a b e f s r
  have hr := residual a b e f s r
  have hh := restore a b e f (r*C) (s*C) (Q a b e f s r) ha (by
    dsimp [base,C] at hr ⊢
    convert hr using 1; ring)
  dsimp [C] at hh
  unfold X Y Z W base
  convert hh using 1; ring

theorem twist (a b e f s r : ℤ) :
    W a b e f s r = 3*e*s*(s-(2*(b+a)*f-e)*r)+b*(b+a)*(b+2*a)*f^3*r^2 := by
  unfold W Q slope
  ring

theorem rescale (a b e f s r u v : ℤ) :
    let g := u^3*v^2
    Q a b (u*e) (u*f) (u*v*s) (v*r)=g*Q a b e f s r ∧
    X a b (u*e) (u*f) (u*v*s) (v*r)=g*X a b e f s r ∧
    Y a b (u*e) (u*f) (u*v*s) (v*r)=g*Y a b e f s r ∧
    Z a b (u*e) (u*f) (u*v*s) (v*r)=g*Z a b e f s r ∧
    W a b (u*e) (u*f) (u*v*s) (v*r)=g*W a b e f s r := by
  dsimp
  unfold X Y Z W base slope Q
  exact ⟨by ring,by ring,by ring,by ring,by ring⟩

#print axioms residual
#print axioms center
#print axioms restore
#print axioms parametrization
#print axioms twist
#print axioms rescale
end Erdos1107.Conic
