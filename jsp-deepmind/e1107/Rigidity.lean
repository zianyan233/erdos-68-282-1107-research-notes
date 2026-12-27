import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
/-! 三项余量极端轨道的代数内核。系数采用有理数，先平移使三个一次系数之和为 0。 -/
namespace Erdos1107.Rigidity

/-- 三个 b 两两不同的六次情形。h0,…,h5 恰是
    u(t²+a t+x)³+v(t²+b t+y)³+w(t²+c t+z)³ 的非常数系数消失。 -/
theorem centred {u v w a b c x y z : ℚ}
    (hu : u≠0) (hv : v≠0) (hw : w≠0)
    (hab : a≠b) (hca : c≠a) (hcb : c≠b) (h : a+b+c=0)
    (h0 : u+v+w=0) (h1 : u*a+v*b+w*c=0)
    (h2 : u*(a^2+x)+v*(b^2+y)+w*(c^2+z)=0)
    (h3 : u*(a^3+6*a*x)+v*(b^3+6*b*y)+w*(c^3+6*c*z)=0)
    (h4 : u*x*(a^2+x)+v*y*(b^2+y)+w*z*(c^2+z)=0)
    (h5 : u*a*x^2+v*b*y^2+w*c*z^2=0) :
    x= -a^2 ∧ y= -b^2 ∧ z= -c^2 ∧ (a=0 ∨ b=0 ∨ c=0) := by
  have hn : u*a^2+v*b^2+w*c^2≠0 := by
    intro hh
    apply mul_ne_zero (mul_ne_zero hw (sub_ne_zero.mpr hca)) (sub_ne_zero.mpr hcb)
    linear_combination hh - (a+b)*h1 + (a*b)*h0
  have cub : u*a^3+v*b^3+w*c^3=0 := by
    linear_combination (u*a^2+v*b^2+w*c^2)*h - (a*b+a*c+b*c)*h1 + (a*b*c)*h0
  have ht : u*a*(a^2+x)+v*b*(b^2+y)+w*c*(c^2+z)=0 := by
    linear_combination h3 / 6 + 5*cub / 6
  have ex : a^2+x=c^2+z := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show u*(a-b)*(a^2+x-(c^2+z))=0 from ?_)).resolve_left
      (mul_ne_zero hu (sub_ne_zero.mpr hab))
    linear_combination ht - b*h2 - (c^2+z)*h1 + b*(c^2+z)*h0
  have ey : b^2+y=c^2+z := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show v*(b-a)*(b^2+y-(c^2+z))=0 from ?_)).resolve_left
      (mul_ne_zero hv (sub_ne_zero.mpr hab.symm))
    linear_combination ht - a*h2 - (c^2+z)*h1 + a*(c^2+z)*h0
  have ez : c^2+z=0 := by
    apply (mul_eq_zero.mp
      (show (u*a^2+v*b^2+w*c^2)*(c^2+z)=0 from ?_)).resolve_left hn
    linear_combination (c^2+z)*h2 - h4 + (u*x)*ex + (v*y)*ey
  have ex' : x= -a^2 := by linear_combination ex + ez
  have ey' : y= -b^2 := by linear_combination ey + ez
  have ez' : z= -c^2 := by linear_combination ez
  refine ⟨ex',ey',ez',?_⟩
  rw [ex',ey',ez'] at h5
  have hh : a*b*c*(u*a^2+v*b^2+w*c^2)=0 := by
    linear_combination h5 + (a*b+a*c+b*c)*cub - (u*a^4+v*b^4+w*c^4)*h
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hn) with e|e
  · exact (mul_eq_zero.mp e).imp_right Or.inl
  · exact Or.inr (Or.inr e)

/-- 另两项为立方之差，第三项是平移五次幂时，不存在非零常数和。 -/
theorem no_five {p q r d a : ℚ} (hp : p≠0) (ha : a≠0)
    (h5 : 6*p^2=d) (h4 : 12*p*q= -5*a*d)
    (h2 : 12*q*r= -10*d*a^3) (h1 : 6*r^2=5*d*a^4) : False := by
  have eq : q= -(5*a*p)/2 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show p*(q- -(5*a*p)/2)=0 from ?_)).resolve_left hp
    linear_combination h4/12 + (5*a)*h5/12
  rw [eq] at h2
  have er : r=2*a^2*p := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show a*p*(r-2*a^2*p)=0 from ?_)).resolve_left (mul_ne_zero ha hp)
    linear_combination -h2/30 - (a^3)*h5/3
  rw [er] at h1
  apply mul_ne_zero (pow_ne_zero 4 ha) (pow_ne_zero 2 hp)
  linear_combination -h1/6 + (5*a^4)*h5/6

theorem normalise {u v w a : ℚ}
    (ha : a≠0) (h0 : u+v+w=0) (h1 : u*(-a)+v*0+w*a=0) (t : ℚ) :
    w=u ∧ v= -2*u ∧
    u*(t^2-a*t-a^2)^3+v*(t^2)^3+w*(t^2+a*t-a^2)^3= -2*u*a^6 := by
  have ew : w=u := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show a*(w-u)=0 from ?_)).resolve_left ha
    linear_combination h1
  have ev : v= -2*u := by linear_combination h0 - ew
  refine ⟨ew,ev,?_⟩
  rw [ev,ew]
  ring

#print axioms centred
#print axioms no_five
#print axioms normalise
end Erdos1107.Rigidity
