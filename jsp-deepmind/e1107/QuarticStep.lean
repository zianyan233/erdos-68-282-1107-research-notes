import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Int.ModEq
/-! 全系数六次窗：不使用椭圆曲线定理的四次曲面迭代。 -/
namespace Erdos1107.Twist

structure Point where
  X : ℤ
  Y : ℤ
  Z : ℤ

structure Coeff where
  a : ℤ
  b : ℤ
  d : ℤ
  t : ℤ
  w : ℤ
  r : ℤ

def step (f : Coeff) (P : Point) : Point :=
  ⟨f.a*P.X*P.Y+f.b*P.Z, f.d*P.Y^2-f.t*P.X^2,
    (f.d*P.Y^2+f.t*P.X^2)*f.a*P.Z+f.w*P.X*P.Y*(f.d*P.X^2+f.r*P.Y^2)⟩

def Curve (h q : ℤ) (P : Point) : Prop :=
    h*P.X^4+q*P.Y^4=(h+q)*P.Z^2

def basic (h q : ℤ) : Coeff :=
   ⟨(h+q)^2+4*h*q,2*(h+q)*(q-h),(q-h)^2,4*h*(h+q),4*h*(q-h),4*q*(h+q)⟩

set_option maxHeartbeats 4000000 in
lemma preserve {h q : ℤ} {P : Point} (he : Curve h q P) :
    Curve h q (step (basic h q) P) := by
  let f := basic h q
  let g := 2*(q-h)
  let W := h*P.X^4+q*P.Y^4
  let R := (f.d*P.Y^2+f.t*P.X^2)*f.a
  unfold Curve at *
  let K := h*g^4*(h+q)^2*((h+q)*P.Z^2+W)+
    4*h*f.a*P.X*P.Y*g^3*(h+q)^2*P.Z+
    6*h*f.a^2*P.X^2*P.Y^2*g^2*(h+q)-R^2
  dsimp only [step,basic]
  linear_combination (norm := (dsimp only [K,R,W,g,f,basic]; ring1)) -K*he

def Valid (h q s : ℤ) (f : Coeff) : Prop :=
    s≠0 ∧ s*f.a=(basic h q).a ∧ s*f.b=(basic h q).b ∧
    s*f.d=(basic h q).d ∧ s*f.t=(basic h q).t ∧ s*f.w=(basic h q).w ∧
    s*f.r=(basic h q).r

lemma scale {h q s : ℤ} {f : Coeff} (hv : Valid h q s f) (P : Point) :
    let T := step f P
    step (basic h q) P=⟨s*T.X,s*T.Y,s^2*T.Z⟩ := by
  obtain ⟨_,ha,hb,hd,ht,hw,hr⟩ := hv
  dsimp only [step]
  rw [←ha,←hb,←hd,←ht,←hw,←hr]
  congr 1 <;> ring

theorem advance {h q s : ℤ} {f : Coeff} (hv : Valid h q s f) {P : Point}
    (he : Curve h q P) : Curve h q (step f P) := by
  have ht := preserve he
  rw [scale hv] at ht
  dsimp only [Curve] at ht ⊢
  apply mul_left_cancel₀ (pow_ne_zero 4 hv.1)
  linear_combination ht

#print axioms preserve
#print axioms scale
#print axioms advance
end Erdos1107.Twist
