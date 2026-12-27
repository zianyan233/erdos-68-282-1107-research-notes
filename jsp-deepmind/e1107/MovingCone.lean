import ConicLift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! 有理切点清分母后的余圆锥。a 不限大小，m 的新关系和缩放都在末尾检验。 -/
namespace Erdos1107.Moving.Cone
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

theorem center (a b H T : ℤ) :
    (a*H+b*T)^3 + a^2*b*(H-T)^3 - (a^2*(b+a))*H^3 =
      b*(b+a)*T^2*(3*a*H+(b-a)*T) := by
  ring

theorem restore (a b e f K V H : ℤ)
    (hc : 3*e*V*(2*(a*H+b*(f*K))-e*K-V)=
      b*(b+a)*f^2*K*(3*a*H+(b-a)*f*K)) :
    let S := a*H+b*(f*K)
    (S-V)^3+(e*K+V-S)^3+(S-e*K)^3+a^2*b*(H-f*K)^3=a^2*(b+a)*H^3 := by
  dsimp
  linear_combination center a b H (f*K) - K*hc

theorem parametrization (a b e f s r : ℤ) :
    (X a b e f s r)^3+(Y a b e f s r)^3+(Z a b e f s r)^3+
      a^2*b*(W a b e f s r)^3=a^2*(b+a)*(Q a b e f s r)^3 := by
  let C := slope a b e f s r
  have hr := residual a b e f s r
  have hh := restore a b e f (r*C) (s*C) (Q a b e f s r) (by
    dsimp [base,C] at hr ⊢
    convert hr using 1; ring)
  dsimp [C] at hh
  unfold X Y Z W base
  convert hh using 1; ring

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


theorem lift (m D p d c x y z t : ℕ) (a b u e f s r : ℤ)
    (hm : (d:ℤ)^3*m=a^2*(b+a)) (hu : (D:ℤ)*u^3=a^2*b)
    (hd : 0<d) (hc : 0<c) (hp : 0<p)
    (hH : Q a b e f s r = (c:ℤ)*p)
    (hX : X a b e f s r = (d:ℤ)*c*x)
    (hY : Y a b e f s r = (d:ℤ)*c*y)
    (hZ : Z a b e f s r = (d:ℤ)*c*z)
    (hW : u*W a b e f s r = (d:ℤ)*c*t) :
    0 < m → 0 < x^3+y^3+z^3+D*t^3 ∧ x^3+y^3+z^3+D*t^3=m*p^3 := by
  intro h
  have hi := parametrization a b e f s r
  rw [hH,hX,hY,hZ,← hm,← hu,mul_assoc (D:ℤ),← mul_pow,hW] at hi
  have hn : ((d:ℤ)*c)^3≠0 := by positivity
  have he : (x:ℤ)^3+y^3+z^3+(D:ℤ)*t^3=(m:ℤ)*p^3 := by
    apply mul_left_cancel₀ hn
    linear_combination hi
  have e0 : x^3+y^3+z^3+D*t^3=m*p^3 := by exact_mod_cast he
  rw [e0]
  exact ⟨by positivity,rfl⟩

theorem original {m D p x y z t : ℕ} (hD : Nat.Full 3 D)
    (he : x^3+y^3+z^3+D*t^3=m*p^3) : SumOfRPowerful 3 (m*p^3) := by
  refine ⟨[x^3,y^3,z^3,D*t^3],le_rfl,?_,?_⟩
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · exact full_pow _ _
    · exact full_pow _ _
    · exact full_pow _ _
    · exact full_mul hD (full_pow _ _)
  · simpa [add_assoc] using he

#print axioms residual
#print axioms center
#print axioms restore
#print axioms parametrization
#print axioms rescale
#print axioms lift
#print axioms original
end Erdos1107.Moving.Cone
