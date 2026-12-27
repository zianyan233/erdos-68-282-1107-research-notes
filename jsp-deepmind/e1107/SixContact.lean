import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
/-! 六次幂提升：三阶接触、余项、中点与两种有限处约化。 -/
namespace Erdos1107.Contact

variable {K : Type} [Field K]

def a (k b : K) := 1-5*k+6*b
def q (k b : K) := (b+1)*(b-k)
def e (k b : K) := (b-k)*((k+1)*b-k*(k-1))
def f (k b : K) :=
  (k+1)*b^3-3*k^2*b^2+3*k^2*(k-1)*b-k^2*(k-1)^2
def x (b H T : K) := H^2+H*T+b*T^2
def y (k b H T : K) := H^2+k*H*T+k*(b+1-k)*T^2
def L (k b : K) := 3*(e k b-(q k b)^2/a k b)
def G (k b : K) := f k b-(q k b)^3/(a k b)^2

theorem pair (k b H T : K) :
    y k b H T-k*x b H T=(1-k)*(H^2+k*T^2) := by unfold x y;ring

set_option maxHeartbeats 1000000 in
theorem third_order (m k b H T : K) (hk : k-1≠0) :
    m*H^6-m*k/(k-1)*(x b H T)^3+m/(k-1)*(y k b H T)^3=
    m*k*T^3*(a k b*H^3+3*q k b*H^2*T+3*e k b*H*T^2+f k b*T^3) := by
  field_simp
  unfold x y a q e f
  ring

lemma peel (a q e f H T : K) (ha : a≠0) :
    a*H^3+3*q*H^2*T+3*e*H*T^2+f*T^3=
    (a*H+q*T)^3/a^2+T^2*(3*(e-q^2/a)*H+(f-q^3/a^2)*T) := by
  field_simp
  ring

theorem contact (m k b H T : K) (hk : k-1≠0) (ha : a k b≠0) :
    m*k/(k-1)*(x b H T)^3+(-m/(k-1))*(y k b H T)^3+
    m*k/(a k b)^2*T^3*(a k b*H+q k b*T)^3+
    m*k*T^5*(L k b*H+G k b*T)=m*H^6 := by
  have he := third_order m k b H T hk
  rw [peel _ _ _ _ _ _ ha] at he
  unfold L G
  linear_combination -he

theorem edge (k : ℚ) :
    x (1/4+(k-1)/2) (-1/2) 1 = (k-1)/2 ∧
    y k (1/4+(k-1)/2) (-1/2) 1 = -(k-1)*(1/4+k/2) := by
  unfold x y
  constructor <;> ring

theorem limit_check :
    a (1:ℚ) (1/4)= -5/2 ∧ q (1:ℚ) (1/4)= -15/16 ∧
    L (1:ℚ) (1/4)= -9/128 ∧ G (1:ℚ) (1/4)= -25/1024 ∧
    (a (1:ℚ) (1/4)*(-1/2)+q (1:ℚ) (1/4))^3/(a (1:ℚ) (1/4))^2=5/1024 ∧
    L (1:ℚ) (1/4)*(-1/2)+G (1:ℚ) (1/4)=11/1024 := by
  norm_num [a,q,e,f,L,G]

def w (u : K) := a 1 (-u^2-u)*u+q 1 (-u^2-u)
def J (u : K) := u^6*(a 1 (-u^2-u))^2-(w u)^3

theorem deep_checks :
    (a (1:ℚ) (-2),w (1:ℚ),J (1:ℚ))=(-16,-13,2453) ∧
    (a (1:ℚ) (-6),w (2:ℚ),J (2:ℚ))=(-40,-45,193525) := by
  norm_num [J,w,q,a]

theorem simple (u : K) (h : u^2= -1) :
    a 1 (-u^2-u)=2-6*u ∧ w u=5 ∧ J u= -(93-24*u) ∧
      (2-6*u)*(2+6*u)=40 := by
  have ha : a 1 (-u^2-u)=2-6*u := by unfold a;rw [h]; ring
  have hw : w u=5 := by
    unfold w
    rw [ha]
    unfold q
    rw [h]
    linear_combination -5*h
  refine ⟨ha,hw,?_,?_⟩
  · unfold J
    rw [hw,ha,show u^6=(u^2)^3 by ring,h]
    linear_combination -36*h
  · linear_combination -36*h

#print axioms pair
#print axioms third_order
#print axioms peel
#print axioms contact
#print axioms edge
#print axioms limit_check
#print axioms deep_checks
#print axioms simple
end Erdos1107.Contact
