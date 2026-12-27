import UnitPencil
import FlexArc
namespace Erdos1107.UnitPencil
open Nat

def A (k j : ℤ) := 40*j^2+(20*k+1)*j-10*k^2-k
def B (k j : ℤ) := 450*k^2+45*k+3+(60*k+3)*5*j-200*j^2
def C (k j : ℤ) := 800*k^2+70*k+7+40*j-800*k*j-800*j^2
def D (k j : ℤ) := 800*k^2+90*k+8-120*j-800*k*j-800*j^2

set_option maxHeartbeats 1000000 in
theorem formula (k j : ℤ) :
    4*(20000*A k j^3+32*B k j^3+C k j^3+D k j^3)=
    P (20*k+1)+4*(300*(20*k+1)*(3*(20*k+1)^4-((20*k+1)^2+16)))*j := by
  unfold A B C D P
  ring

theorem pos {v i : ℕ} (hv : 1≤v) (hi : i≤v) :
    let k : ℤ := 10*v+1
    let j : ℤ := 4*v+i
    0<A k j ∧ 0<B k j ∧ 0<C k j ∧ 0<D k j := by
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le hi
  subst v
  dsimp [A,B,C,D]
  cases i with
  | zero =>
    cases w with
    | zero => omega
    | succ w => push_cast; refine ⟨?_,?_,?_,?_⟩ <;> ring_nf <;> positivity
  | succ i => push_cast; refine ⟨?_,?_,?_,?_⟩ <;> ring_nf <;> positivity

theorem valid {v i : ℕ} (hv : 1≤v) (hi : i≤v) :
    Flex.PositiveFour (H v+L v*(4*v+i)) := by
  let k : ℤ := 10*v+1
  let j : ℤ := 4*v+i
  obtain ⟨h1,h2,h3,h4⟩ := pos hv hi
  change 0<A k j at h1
  have hx : 0<(A k j).toNat := by omega
  change 0<B k j at h2
  have hy : 0<(B k j).toNat := by omega
  change 0<C k j at h3
  have hz : 0<(C k j).toNat := by omega
  change 0<D k j at h4
  have hw : 0<(D k j).toNat := by omega
  have f2 : Full 3 32 := full_of_le_full 3 32 (by decide : 3≤5) (full_pow 2 5)
  have f5 : Full 3 625 := full_of_le_full 3 625 (by decide : 3≤4) (full_pow 5 4)
  have f0 : Full 3 20000 := full_mul f2 f5
  refine ⟨20000*(A k j).toNat^3,32*(B k j).toNat^3,(C k j).toNat^3,(D k j).toNat^3,
    by positivity,by positivity,by positivity,by positivity,full_mul f0 (full_pow _ _),
    full_mul f2 (full_pow _ _),full_pow _ _,full_pow _ _,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0<4 by decide)
  rw [Nat.mul_add 4 (H v),scale]
  apply Int.ofNat_injective
  simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_pow,Int.natCast_mul,
    Int.toNat_of_nonneg h1.le, Int.toNat_of_nonneg h2.le, Int.toNat_of_nonneg h3.le,
    Int.toNat_of_nonneg h4.le]
  have hf := formula k j
  unfold L U
  rw [Int.natCast_mul, Int.natCast_sub (Upos v).le]
  unfold P X at *
  dsimp [j,k] at hf
  dsimp [j,k]
  linear_combination hf

/-- 任意长度，公差与第一项互素。 -/
theorem long (m : ℕ) (hm : 0<m) :
    let v := 255459*m
    let n := H v + L v*(4*v)
    0<L v ∧ Coprime n (L v) ∧ ∀ i≤v, SumOfRPowerful 3 (n+L v*i) := by
  intro v n
  refine ⟨Lpos v,(coprime_add_mul_left_left _ _ _).mpr (unit m),?_⟩
  intro i hi
  dsimp [n]
  rw [add_assoc,←Nat.mul_add]
  exact Flex.positive_goal (valid (by dsimp [v]; omega) hi)

#print axioms formula
#print axioms pos
#print axioms valid
#print axioms long
end Erdos1107.UnitPencil
