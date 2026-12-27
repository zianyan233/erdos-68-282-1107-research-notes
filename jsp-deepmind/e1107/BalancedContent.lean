import BalancedNecessary
namespace Erdos1107.BalancedShape
variable {S g a b c A B C L : ℤ}

/-- 固定 S,g 后所有截距、平移后的目标都满足同一强整除。 -/
theorem content (h : Shape S g a b c A B C L) (hs : 0<S) (hg : g≠0) :
    S^3 ∣ 16*g*(F S A B C)^3 := by
  obtain ⟨e,hA,hB,_,_⟩ := invariant h hs
  let J := S*C+2*A*B
  let U := S^2+3*(A^2+B^2)
  let y := 2*a*C-A*(c+e)
  let z := 2*b*C+B*(e-c)
  have hy : 2*a*J=S*y := by
    apply mul_left_cancel₀ (show 2*g≠0 by positivity)
    dsimp [J,y]
    linear_combination a*A*hB + A*(c+e)*h.quad
  have hz : 2*b*J=S*z := by
    apply mul_left_cancel₀ (show 2*g≠0 by positivity)
    dsimp [J,z]
    linear_combination b*B*hA + B*(c-e)*h.quad
  have hj : 4*g*J+S*(a^2+b^2)=0 := h.top
  have hj2 : 8*g*J^2 = -S^2*(a*y+b*z) := by
    linear_combination 2*J*hj - S*a*hy - S*b*hz
  have hj3 : 16*g*J^3 = -S^3*(y^2+z^2) := by
    linear_combination 4*J^2*hj - S*(2*a*J+S*y)*hy - S*(2*b*J+S*z)*hz
  rw [show F S A B C = S*U+3*C*J by unfold F; dsimp [U,J]; ring]
  refine ⟨16*g*U^3-36*C*U^2*(a^2+b^2)-54*C^2*U*(a*y+b*z)-27*C^3*(y^2+z^2),?_⟩
  linear_combination 36*S^2*C*U^2*hj + 54*S*C^2*U*hj2 + 27*C^3*hj3

theorem uniform (h : Shape S g a b c A B C L) (hs : 0<S) (hg : 0<g) (t : ℤ) :
    S^3 ∣ 16*g*(F S A B C+16*L*t)^3 := by
  rw [←suff h]
  apply content (a:=a) (b:=b) (c:=c+8*g*t) (L:=L) _ hs hg.ne'
  apply necessary hg
  intro v
  rw [show A+a*t+a*v=A+a*(t+v) by ring,show B+b*t+b*v=B+b*(t+v) by ring,
    show C+c*t+4*g*t^2+(c+8*g*t)*v+4*g*v^2=C+c*(t+v)+4*g*(t+v)^2 by ring]
  rw [suff h,suff h]
  ring

#print axioms content
#print axioms uniform
end Erdos1107.BalancedShape
