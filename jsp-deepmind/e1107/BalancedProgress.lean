import Pencils
import Mathlib.Tactic.Positivity
namespace Erdos1107.BalancedProgress
open Nat

def small (q _T t : ℤ) := 2*q+2*q^3*t^2-(2+4*q^2)*t
def big (q T t : ℤ) := 2*q^3*T^2+4*q*T-small q T t
def delta (q T t : ℤ) := T+2*q*t-2
def dev (q T t : ℤ) := 2*q^3*T*t+2*q*t-T*(1+2*q^2)-2

def f {R : Type} [CommSemiring R] (q T t : R) :=
  T*(q^2*T+2)*(q*(16*q^6*T^4+64*q^4*T^3+112*q^2*T^2+12*T^2+48*T)+48*(q^2*T+1)*t)

set_option maxHeartbeats 2000000 in
theorem formula (q T t : ℤ) :
    (small q T t - delta q T t)^3 + (small q T t + delta q T t)^3 +
    (big q T t - dev q T t)^3 + (big q T t + dev q T t)^3 = f q T t := by
  unfold f big small delta dev
  ring

set_option maxHeartbeats 1400000 in
theorem pos (q v j : ℕ) :
    let Q : ℤ := q+1
    let T : ℤ := 12*(j+v+3)
    let t : ℤ := 3*(j+v+3)+j
    0 < small Q T t - delta Q T t ∧ 0 < small Q T t + delta Q T t ∧
    0 < big Q T t - dev Q T t ∧ 0 < big Q T t + dev Q T t := by
  dsimp [big,small,delta,dev]
  refine ⟨?_,?_,?_,?_⟩ <;> ring_nf <;> positivity

/-- 纯立方四项，每个 Q 和长度 u+1 都有一条整段正表示。 -/
theorem sweep (Q u j : ℕ) (hq : 1≤Q) (hj : j≤u) :
    let T := 12*(u+3)
    SumOfRPowerful 3 (f Q T (3*(u+3)) + 48*T*(Q^2*T+2)*(Q^2*T+1)*j) := by
  intro T
  let t := 3*(u+3)+j
  rw [show f Q T (3*(u+3)) + 48*T*(Q^2*T+2)*(Q^2*T+1)*j = f Q T t by
    unfold f; dsimp [t]; ring]
  obtain ⟨q,hq'⟩ := Nat.exists_eq_add_of_le hq
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hj
  have hp : 0 < small Q T t - delta Q T t ∧ 0 < small Q T t + delta Q T t ∧
      0 < big Q T t - dev Q T t ∧ 0 < big Q T t + dev Q T t := by
    dsimp [T,t]
    rw [hq',hv,add_comm 1 q]
    push_cast
    exact pos q v j
  obtain ⟨hx,hy,hz,hw⟩ := hp
  apply (four_iff _).mpr
  refine ⟨_,_,_,_,full_pow (small Q T t-delta Q T t).toNat 3,
    full_pow (small Q T t+delta Q T t).toNat 3, full_pow (big Q T t-dev Q T t).toNat 3,
    full_pow (big Q T t+dev Q T t).toNat 3,?_⟩
  apply Int.ofNat_injective
  simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_pow,Int.toNat_of_nonneg hx.le,
    Int.toNat_of_nonneg hy.le,Int.toNat_of_nonneg hz.le,Int.toNat_of_nonneg hw.le]
  rw [formula]
  unfold f
  push_cast
  rfl

#print axioms formula
#print axioms pos
#print axioms sweep
end Erdos1107.BalancedProgress
