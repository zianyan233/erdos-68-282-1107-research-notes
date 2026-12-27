import BalancedBound
namespace Erdos1107.BalancedShape
variable {S g a b c A B C L : ℤ}

set_option maxHeartbeats 2000000 in
theorem constant {s : ℤ} (hg : 0<g)
    (h : ∀ t : ℤ, F (S+s*t) (A+a*t) (B+b*t) (C+c*t+4*g*t^2)=F S A B C+16*L*t) :
    s=0 := by
  unfold F at h
  apply mul_left_cancel₀ (show (5760:ℤ)*g^2≠0 by positivity)
  linear_combination h 3-5*h 2+10*h 1-10*h 0+5*h (-1)-h (-2)

set_option maxHeartbeats 3000000 in
/-- 有无穷多个扫描点时，多项式延拓后可直接应用本结论。 -/
theorem necessary (hg : 0<g)
    (h : ∀ t : ℤ, F S (A+a*t) (B+b*t) (C+c*t+4*g*t^2)=F S A B C+16*L*t) :
    Shape S g a b c A B C L := by
  unfold F at h
  have hq : 2*g*S+a*b=0 := by
    apply mul_left_cancel₀ (show (576:ℤ)*g≠0 by positivity)
    linear_combination h 2-4*h 1+6*h 0-4*h (-1)+h (-2)
  have hl : c*S+2*(a*B+b*A)=0 := by
    apply mul_left_cancel₀ (show (144:ℤ)*g≠0 by positivity)
    linear_combination h 2-2*h 1+2*h (-1)-h (-2)-72*c*hq
  have ht : 4*g*(S*C+2*A*B)+S*(a^2+b^2)=0 := by
    apply mul_left_cancel₀ (show (6:ℤ)≠0 by decide)
    linear_combination h 1+h (-1) - (12*C+48*g)*hq - 6*c*hl
  refine ⟨hq,hl,ht,?_⟩
  linear_combination -(h 1) + 3*ht + 3*(C+c+4*g)*hl + 6*(C+c+4*g)*hq

theorem suff (h : Shape S g a b c A B C L) (t : ℤ) :
    F S (A+a*t) (B+b*t) (C+c*t+4*g*t^2)=F S A B C+16*L*t := by
  unfold F
  linear_combination 3*t^2*h.top + 3*t*(C+c*t+4*g*t^2)*h.lin +
    6*t^2*(C+c*t+4*g*t^2)*h.quad - t*h.gap

#print axioms constant
#print axioms necessary
#print axioms suff
end Erdos1107.BalancedShape
