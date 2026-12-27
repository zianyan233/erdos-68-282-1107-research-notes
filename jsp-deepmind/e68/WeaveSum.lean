import WeaveNode
namespace E68.Crown.Patch
open Finset
noncomputable section
set_option maxHeartbeats 1600000
variable {ι κ F : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Field F]

theorem pair (A B : F) (x : ι → F) (k : ℕ) :
    ∑ a, ∑ b, ((if a=b then A else 0)-B)*(x a*x b)^k =
      A*(∑ a,x a^(2*k)) - B*(∑ a,x a^k)^2 := by
  simp_rw [mul_pow,sub_mul,ite_mul,zero_mul,sum_sub_distrib]
  rw [mul_sum,sq,show (∑ a,x a^k)*(∑ a,x a^k) =
    ∑ a,∑ b,x a^k*x b^k by rw [sum_mul];simp_rw [mul_sum]]
  simp_rw [mul_sum]
  simp [pow_mul',sq]

theorem triple (A B : F) (x : ι → F) (y : κ → F) (k : ℕ) :
    (∑ a, ∑ b, ∑ c, ((if a=b then A else 0)-B)*(x a*x b*y c)^k) +
    (∑ a, ∑ b, ∑ c, (-((if b=c then A else 0)+B))*(x a*y b*y c)^k) =
      (A*(∑ a,x a^(2*k))-B*(∑ a,x a^k)^2)*(∑ c,y c^k) -
      (A*(∑ b,y b^(2*k))+B*(∑ b,y b^k)^2)*(∑ a,x a^k) := by
  rw [←pair,show A*(∑ b,y b^(2*k))+B*(∑ b,y b^k)^2 =
    A*(∑ b,y b^(2*k))-(-B)*(∑ b,y b^k)^2 by ring,←pair,sub_eq_add_neg]
  congr 1
  · simp_rw [sum_mul,mul_sum,mul_pow,mul_assoc]
  rw [mul_comm, sum_mul,←sum_neg_distrib]
  apply sum_congr rfl
  intro a _
  rw [mul_sum,←sum_neg_distrib]
  apply sum_congr rfl
  intro b _
  rw [mul_sum,←sum_neg_distrib]
  apply sum_congr rfl
  intro c _
  rw [mul_pow,mul_pow,mul_pow];ring

#print axioms pair
#print axioms triple
end
end E68.Crown.Patch
