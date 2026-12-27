import BalancedProgress
namespace Erdos1107.BalancedShape

/-- 16 倍的立方和。 -/
def F (S A B C : ℤ) := S^3+3*S*(A^2+B^2+C^2)+6*A*B*C

theorem hadamard (x y z w : ℤ) :
    F (x+y+z+w) (x+y-z-w) (x-y-z+w) (x-y+z-w) = 16*(x^3+y^3+z^3+w^3) := by
  unfold F
  ring

structure Shape (S g a b c A B C L : ℤ) : Prop where
  quad : 2*g*S+a*b=0
  lin : c*S+2*(a*B+b*A)=0
  top : 4*g*(S*C+2*A*B)+S*(a^2+b^2)=0
  gap : 16*L=6*S*(a*A+b*B)+3*c*(S*C+2*A*B)

variable {S g a b c A B C L : ℤ}

/-- 不须预设扫描段的截距或斜率。 -/
theorem invariant (h : Shape S g a b c A B C L) (hs : 0<S) :
    ∃ e : ℤ, 8*g*A=a*(c-e) ∧ 8*g*B=b*(c+e) ∧
      e^2=c^2-4*(a^2+b^2)-16*g*C ∧ 64*g*L=3*S*e*(b^2-a^2) := by
  have he : (2*(b*A-a*B))^2 = S^2*(c^2-4*(a^2+b^2)-16*g*C) := by
    linear_combination (-16*A*B)*h.quad+(2*(a*B+b*A)-c*S)*h.lin+4*S*h.top
  have hd : S ∣ 2*(b*A-a*B) := (Int.pow_dvd_pow_iff two_ne_zero).mp ⟨_,he⟩
  obtain ⟨e,he'⟩ := hd
  have hA : 8*g*A=a*(c-e) := by
    apply mul_left_cancel₀ hs.ne'
    linear_combination 4*A*h.quad - a*h.lin - a*he'
  have hB : 8*g*B=b*(c+e) := by
    apply mul_left_cancel₀ hs.ne'
    linear_combination 4*B*h.quad - b*h.lin + b*he'
  refine ⟨e,hA,hB,?_,?_⟩
  · rw [he',mul_pow] at he
    exact mul_left_cancel₀ (pow_ne_zero 2 hs.ne') he
  · linear_combination 4*g*h.gap + 3*c*h.top + 3*S*a*hA + 3*S*b*hB

theorem divide (h : Shape S g a b c A B C L) (hs : 0<S) :
    g ∣ 4*(a+b)^3 := by
  obtain ⟨e,hA,hB,he,_⟩ := invariant h hs
  refine ⟨8*A*(c+e)+8*B*(c-e)-16*(a+b)*C-16*S*(a+b),?_⟩
  linear_combination -(c+e)*hA - (c-e)*hB + (a+b)*he + 8*(a+b)*h.quad

#print axioms hadamard
#print axioms invariant
#print axioms divide
end Erdos1107.BalancedShape
