import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.Order.Basic

/-! 一正三负二次根线性族的步长障碍。
    f_i=d_i+B，这里的 x,y,z 指 f_1,f_2,f_3。 -/
namespace Erdos1107.Slope
def S (a b c : ℤ) : ℤ := a^2+b^2+c^2
def L (a b c x y z B : ℤ) : ℤ := 3*(a*(x-B)^2+b*(y-B)^2+c*(z-B)^2)
def Top (a b c x y z : ℤ) : Prop :=
  a+b+c=0 ∧ x+y+z=S a b c ∧ 2*(a*x+b*y+c*z)=a*b*c

variable {a b c x y z B : ℤ}

lemma Top.rot (h : Top a b c x y z) : Top b c a y z x := by
  unfold Top S at *
  obtain ⟨h1,h2,h3⟩ := h
  exact ⟨by omega, by omega, by linear_combination h3⟩

lemma rot (a b c x y z B : ℤ) : L b c a y z x B=L a b c x y z B := by
  unfold L
  ring

/-- 高次项消去和二次系数条件对应线性恒等式。 -/
theorem pencil (h : Top a b c x y z)
    (hB : B*S a b c=x^2+y^2+z^2-(a^2*x+b^2*y+c^2*z)) (t : ℤ) :
    3*(t^2+B)^3 + (x-(t^2+B)+a*t)^3 + (y-(t^2+B)+b*t)^3 +
      (z-(t^2+B)+c*t)^3 =
      3*B^3+(x-B)^3+(y-B)^3+(z-B)^3 + L a b c x y z B*t := by
  unfold Top S at h
  unfold S at hB
  unfold L
  obtain ⟨h1,h2,h3⟩ := h
  linear_combination
    (3*t^5+(6*B+a^2+b^2+c^2-a*b-a*c-b*c)*t^3)*h1 +
    (3*t^4+6*B*t^2)*h2 - (3*t^3)*h3 + (3*t^2)*hB

theorem identity (h : Top a b c x y z) (B : ℤ) :
    24*L a b c x y z B*a =
    b*c*(25*a^2*S a b c-72*a^2*B-2*(6*(z-y)-(c^2-b^2))^2) := by
  unfold Top S at h
  unfold L S
  obtain ⟨h1,h2,h3⟩ := h
  have ec : c= -a-b := by omega
  have ez : z=a^2+b^2+c^2-x-y := by omega
  subst z
  subst c
  let m := -a-b
  let w := a^2+b^2+m^2-x-y
  let ρ := a*(a^2+b^2+m^2)+(b-m)*(w-y)
  linear_combination (18*(a*x+ρ)-72*a*B+6*a*b*m)*h3

lemma nonzero (h : Top a b c x y z) (hn : L a b c x y z B≠0) : a≠0 := by
  intro ha
  apply hn
  unfold L
  obtain ⟨h1,_,h3⟩ := h
  subst a
  have ec : c= -b := by omega
  subst c
  have he : b*y-b*z=0 := by nlinarith
  linear_combination (3*(y+z-2*B))*he

lemma one_bound (h : Top a b c x y z) (hn : L a b c x y z B≠0) :
    a^2 ≤ (24*L a b c x y z B)^2 := by
  let p := 24*L a b c x y z B
  have hp : p≠0 := mul_ne_zero (by decide) hn
  have hnb : L b c a y z x B≠0 := by rw [rot]; exact hn
  have hnc : L c a b z x y B≠0 := by rw [rot,rot]; exact hn
  have hbc := mul_ne_zero (nonzero h.rot hnb) (nonzero h.rot.rot hnc)
  have db : c*a ∣ p*b := by
    have e := identity h.rot B
    rw [rot] at e
    exact ⟨_, e⟩
  have dc : a*b ∣ p*c := by
    have e := identity h.rot.rot B
    rw [rot,rot] at e
    exact ⟨_, e⟩
  have d := mul_dvd_mul db dc
  rw [show c*a*(a*b)=b*c*a^2 by ring,show p*b*(p*c)=b*c*p^2 by ring] at d
  obtain ⟨k,hk⟩ := d
  rw [mul_assoc (b*c) (a^2) k] at hk
  exact Int.le_of_dvd (sq_pos_of_ne_zero hp) ⟨k,mul_left_cancel₀ hbc hk⟩

theorem sum_bound (h : Top a b c x y z) (hn : L a b c x y z B≠0) :
    S a b c ≤ 3*(24*L a b c x y z B)^2 := by
  have hb := one_bound h.rot (show L b c a y z x B≠0 by rw [rot]; exact hn)
  have hc := one_bound h.rot.rot (show L c a b z x y B≠0 by rw [rot,rot]; exact hn)
  rw [rot] at hb
  rw [rot,rot] at hc
  unfold S
  linarith [one_bound h hn]

lemma cube_pair {u v : ℤ} (hu : 0≤u) (hv : 0≤v) : u^3+v^3≤(u+v)^3 := by
  nlinarith [mul_nonneg (sq_nonneg u) hv,mul_nonneg hu (sq_nonneg v)]

/-- 在此族中，正目标有显式上限，因而固定步长不可能覆盖任意远处。 -/
theorem height_bound (h : Top a b c x y z) (hn : L a b c x y z B≠0)
    {t : ℤ} (h0 : 0 ≤ t^2+B) (hx : 0 ≤ x-(t^2+B)+a*t)
    (hy : 0 ≤ y-(t^2+B)+b*t) (hz : 0 ≤ z-(t^2+B)+c*t) :
    3*(t^2+B)^3 + (x-(t^2+B)+a*t)^3 + (y-(t^2+B)+b*t)^3 +
      (z-(t^2+B)+c*t)^3 ≤ 27*(24*L a b c x y z B)^6 := by
  let u := t^2+B
  let v := x-(t^2+B)+a*t
  let w := y-(t^2+B)+b*t
  let l := z-(t^2+B)+c*t
  change 0 ≤ u at h0
  change 0 ≤ v at hx
  change 0 ≤ w at hy
  change 0 ≤ l at hz
  change 3*u^3+v^3+w^3+l^3 ≤ _
  have hs : 3*u+v+w+l=S a b c := by
    dsimp [u,v,w,l]
    linear_combination t*h.1 + h.2.1
  have hu : 0 ≤ 3*u := by omega
  have huv := add_nonneg hu hx
  have huv' := add_nonneg huv hy
  have hmax := hs.le.trans (sum_bound h hn)
  calc
    _ ≤ (3*u+v+w+l)^3 := by
      linarith [cube_pair hu hx, cube_pair huv hy, cube_pair huv' hz,
        pow_nonneg h0 3]
    _ ≤ (3*(24*L a b c x y z B)^2)^3 :=
      pow_le_pow_left₀ (add_nonneg huv' hz) hmax 3
    _ = _ := by ring

#print axioms pencil
#print axioms identity
#print axioms nonzero
#print axioms sum_bound
#print axioms height_bound
end Erdos1107.Slope
