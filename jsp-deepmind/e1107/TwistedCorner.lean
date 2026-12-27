import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
/-! BB：误差卷积与平移尾层。实权已足够，不假设权的符号。 -/
noncomputable section
namespace Erdos1107.Layer
open Finset
variable {G : Type*} [AddCommGroup G] [Fintype G]

def err (w R : G → ℝ) (n : G) := ∑ t, w t * R (n-t)
def slice (B : Finset G) (w R : G → ℝ) (u m : G) :=
  ∑ b ∈ B, w (u-b) * R (u-b-m)
def J (B : Finset G) (w R : G → ℝ) := ∑ u, ∑ m, (slice B w R u m)^2
def L (B : Finset G) (w R : G → ℝ) (k u v : G) :=
  ∑ b ∈ B, w (u-b)*R (k-v-b)

private theorem swap {I H : Type*} (s : Finset I) (t : Finset H) (f : I → I → H → H → ℝ) :
    ∑ a ∈ s, ∑ b ∈ s, ∑ u ∈ t, ∑ v ∈ t, f a b u v =
    ∑ u ∈ t, ∑ v ∈ t, ∑ a ∈ s, ∑ b ∈ s, f a b u v := by
  have h (a : I) :
      ∑ b ∈ s, ∑ u ∈ t, ∑ v ∈ t, f a b u v = ∑ u ∈ t, ∑ v ∈ t, ∑ b ∈ s, f a b u v := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp_rw [h]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem exchange (B : Finset G) (w R : G → ℝ) (k : G) :
    ∑ b ∈ B, ∑ c ∈ B, (err w R (k-b-c))^2 =
    ∑ u, ∑ v, L B w R k u v * L B w R k v u := by
  have aux (b c : G) :
      err w R (k-b-c) = ∑ u, w (u-b) * R (k-u-c) := by
    symm
    refine Fintype.sum_equiv (Equiv.subRight b) _ _ (fun u => ?_)
    change _ = w (u-b) * R (k-b-c-(u-b))
    rw [show k-b-c-(u-b) = k-u-c by abel]
  unfold L
  simp_rw [sum_mul_sum]
  rw [swap univ B]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [sq, aux b c]
  conv_lhs =>
    rhs
    rw [show (∑ u, w (u-b) * R (k-u-c)) = (∑ v, w (v-c) * R (k-v-b)) by
      rw [← aux, ← aux, show k-b-c = k-c-b by abel]]
  rw [sum_mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  ring

theorem corner (B : Finset G) (w R : G → ℝ) (k : G) :
    ∑ b ∈ B, ∑ c ∈ B, (err w R (k-b-c))^2 ≤ J B w R := by
  rw [exchange]
  have sqsum : ∑ u, ∑ v, (L B w R k u v)^2 = J B w R := by
    refine sum_congr rfl fun u _ => ?_
    refine Fintype.sum_equiv (Equiv.addRight (u-k)) _ _ fun v => ?_
    change _ = (slice B w R u (v+(u-k)))^2
    congr 1
    unfold L slice
    refine sum_congr rfl fun b _ => ?_
    rw [show u-b-(v+(u-k)) = k-v-b by abel]
  have rev : ∑ u, ∑ v, (L B w R k v u)^2 = J B w R := by
    rw [sum_comm]
    exact sqsum
  have upper :
      ∑ u, ∑ v, L B w R k u v * L B w R k v u ≤
      ∑ u, ∑ v, ((L B w R k u v)^2+(L B w R k v u)^2)*(1/2:ℝ) := by
    refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
    nlinarith [sq_nonneg (L B w R k u v - L B w R k v u)]
  simp_rw [← sum_mul, sum_add_distrib] at upper
  rw [sqsum, rev] at upper
  linarith

#print axioms exchange
#print axioms corner
end Erdos1107.Layer
