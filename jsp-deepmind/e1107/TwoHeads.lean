import QuadResidue
import FlexArc
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! 双首项的可变参数曲线。r 为 a-3b，不是原定义的阶。 -/
namespace Erdos1107.Heads
open Nat

def A (r b : ℕ) := r+3*b
def L (r b : ℕ) := r+6*b
def P (r b : ℕ) := r+4*b
def Q (r b : ℕ) := r+2*b
def D (r b : ℕ) := r^2+6*r*b+12*b^2
def M (r b : ℕ) := r^2+6*r*b+6*b^2
def V (r b : ℕ) := r^2+12*r*b+24*b^2
def R (r b : ℕ) := r*L r b*P r b*Q r b
def K (r b : ℕ) := 9*D r b*(R r b)^2
def W (r b y : ℕ) := 4*(A r b*b)*(y*V r b)
def S (r b j : ℕ) := 3*L r b*Q r b+4*(A r b*b)*j

lemma geom (r b y : ℕ) (hy : y+r^2=12*b^2) :
    M r b+3*b^2=A r b^2 ∧ D r b=A r b^2+3*b^2 ∧
    y+M r b=6*(A r b*b) ∧ V r b=M r b+6*(A r b*b) ∧
    3*L r b*Q r b=2*M r b+V r b ∧ 3*r*P r b+y=2*M r b ∧
    R r b+y*V r b=32*(A r b*b)^2 ∧ D r b^2=R r b+16*(A r b*b)^2 := by
  unfold M D A V R L P Q
  refine ⟨by ring,by ring,?_,by ring,by ring,?_,?_,by ring⟩
  · linarith
  · linarith
  · have ht := congrArg (fun z => z*(r^2+12*r*b+24*b^2)) hy
    linarith

set_option maxHeartbeats 3000000 in
lemma basic (r b t u y : ℕ) (hy : y+r^2=12*b^2) :
    D r b * (2*(A r b*b)*y*(L r b*Q r b)^3*(u+3*t)^4 +
        2*(A r b*b)*V r b*(r*P r b)^3*u^4) +
    81*A r b*(r*L r b)*(P r b*Q r b)^3*t*(L r b*t+2*b*u)^3 +
    3*b*(P r b*Q r b)*(r*L r b)^3*t*(2*A r b*u+3*Q r b*t)^3 =
    D r b * (M r b*(3*L r b*Q r b*t+4*(A r b*b)*u)^4) := by
  let g := D r b*(2*(A r b*b)*(L r b*Q r b)^3*(u+3*t)^4)
  apply Nat.add_right_cancel (m:=r^2*g)
  calc
    _ = (y+r^2)*g + D r b*(2*(A r b*b)*V r b*(r*P r b)^3*u^4) +
        81*A r b*(r*L r b)*(P r b*Q r b)^3*t*(L r b*t+2*b*u)^3 +
        3*b*(P r b*Q r b)*(r*L r b)^3*t*(2*A r b*u+3*Q r b*t)^3 := by
      unfold g;ring
    _ = _ := by rw [hy];unfold g M D A V L P Q;ring

def C₁ (r b : ℕ) := 3^6*A r b*(r*L r b)^3*(P r b*Q r b)^5
def C₂ (r b : ℕ) := 3^3*b*(P r b*Q r b)^3*(r*L r b)^5

lemma four (r b t u y w : ℕ) (hb : 0<b) (hy : y+r^2=12*b^2) (ht : t=K r b*w) :
    2*(A r b*b)*y*(L r b*Q r b)^3*(u+3*t)^4 +
    2*(A r b*b)*V r b*(r*P r b)^3*u^4 +
    C₁ r b*w*(L r b*t+2*b*u)^3 +
    C₂ r b*w*(2*A r b*u+3*Q r b*t)^3 =
    M r b*(3*L r b*Q r b*t+4*(A r b*b)*u)^4 := by
  have h1 : D r b*(C₁ r b*w)=81*A r b*(r*L r b)*(P r b*Q r b)^3*t := by
    rw [ht];unfold C₁ K R;ring
  have h2 : D r b*(C₂ r b*w)=3*b*(P r b*Q r b)*(r*L r b)^3*t := by
    rw [ht];unfold C₂ K R;ring
  apply Nat.eq_of_mul_eq_mul_left (show 0<D r b by unfold D;positivity)
  rw [mul_add,mul_add,←mul_assoc (D r b) (C₁ r b*w),←mul_assoc (D r b) (C₂ r b*w),h1,h2]
  exact basic _ _ _ _ _ hy

#print axioms geom
#print axioms basic
#print axioms four
end Erdos1107.Heads
