import NormInterpolation

/-! BL：移动节点全项分子、分母，极点抵消。 -/
namespace Erdos1107.Norm
noncomputable section
open Finset Polynomial Lagrange
variable {K : Type*} [Field K] [DecidableEq K] (S : Finset K) (M : K[X] →ₗ[K] K)

theorem mass_div {i : K} (hi : i ∈ S) :
    mass S M i = M (nodes (S.erase i)) / (nodes (S.erase i)).eval i := by
  unfold mass nodes
  rw [basis_eq_prod_sub_inv_mul_nodal_div hi, ← nodal_erase_eq_nodal_div hi,
    nodalWeight_eq_eval_nodal_erase_inv, ← smul_eq_C_mul,map_smul,smul_eq_mul,div_eq_mul_inv]
  exact mul_comm .. 

def first := M (nodes S)
def second := M (X*nodes S)
def pole (i : K) := second S M - i * first S M
def num (i : K) :=
  let g := nodes (S.erase i)
  M g * M (X*(X*g)) - M (X*g)^2

theorem moments {i : K} (hi : i ∈ S) :
    let g := nodes (S.erase i)
    first S M = M (X*g)-i*M g ∧ second S M = M (X*(X*g))-i*M (X*g) := by
  dsimp only [first,second,nodes]
  rw [nodal_eq_mul_nodal_erase hi,sub_mul,mul_sub,
    mul_left_comm X (C (id i)) _, map_sub,map_sub,
    ← smul_eq_C_mul, ← smul_eq_C_mul,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact ⟨rfl,rfl⟩

theorem numerator {i : K} (hi : i ∈ S) :
    num S M i = M (nodes (S.erase i)) * pole S M i - first S M ^ 2 := by
  obtain ⟨ha,hb⟩ := moments S M hi
  dsimp only [num,pole]
  rw [ha,hb]
  ring

theorem old_weight {i t : K} (hi : i ∈ S) (ht : t ∉ S)
    (ha : first S M ≠ 0) (hb : second S M = t * first S M) :
    mass (insert t S) M i =
    num S M i / (pole S M i * (nodes (S.erase i)).eval i) := by
  have hn : t ≠ i := fun h => ht (h ▸ hi)
  have he : t ∉ S.erase i := fun h => ht (mem_of_mem_erase h)
  rw [mass_div _ _ (mem_insert_of_mem hi),erase_insert_of_ne hn,insert_node _ he,
    eval_sub,eval_mul,eval_X,eval_C_mul,map_sub,← smul_eq_C_mul,map_smul,smul_eq_mul,
    ← sub_mul,numerator S M hi]
  have hi' := (moments S M hi).1
  rw [pole,hb]
  conv_rhs =>
    arg 1
    rw [show M (nodes (S.erase i)) * (t * first S M - i * first S M) - first S M ^ 2 =
        -first S M * (M (X*nodes (S.erase i)) - t * M (nodes (S.erase i))) by
          rw [hi'];ring]
  rw [show (t*first S M - i*first S M) * (nodes (S.erase i)).eval i =
         -first S M * ((i-t)*(nodes (S.erase i)).eval i) by ring,
       mul_div_mul_left _ _ (neg_ne_zero.mpr ha)]

theorem new_weight {t : K} (ht : t ∉ S)
    (ha : first S M ≠ 0) (hb : second S M = t * first S M) (x y : K) :
    (x+y*t)^(S.card+1) * mass (insert t S) M t =
    (first S M*x+second S M*y)^(S.card+1) / (∏ i ∈ S, pole S M i) := by
  rw [mass_div _ _ (mem_insert_self ..),erase_insert ht]
  have hprod : (∏ i ∈ S, pole S M i) = first S M^S.card * (nodes S).eval t := by
    unfold nodes pole
    rw [eval_nodal,← prod_const,← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [hb,id_eq]
    ring
  rw [hprod,hb,show first S M*x+t*first S M*y=first S M*(x+y*t) by ring,mul_pow,
      pow_succ (first S M),mul_assoc,mul_div_mul_left _ _ (pow_ne_zero _ ha),← mul_div_assoc]
  exact congrArg (fun z => z / (nodes S).eval t) (mul_comm ..)

theorem decomposition (ha : first S M ≠ 0) (hd : ∀ i ∈ S, pole S M i ≠ 0) (x y : K) :
    M (pencil x y (S.card+1)) =
      (first S M*x+second S M*y)^(S.card+1) / (∏ i ∈ S, pole S M i) +
      ∑ i ∈ S, (x+y*i)^(S.card+1) *
        (num S M i / (pole S M i * (nodes (S.erase i)).eval i)) := by
  let t := second S M / first S M
  have hb : second S M = t*first S M := (div_mul_cancel₀ _ ha).symm
  have ht : t ∉ S := fun h => hd t h (sub_eq_zero.mpr hb)
  rw [power S M ht hb, new_weight S M ht ha hb]
  exact congrArg (_ + ·) (sum_congr rfl fun i hi => congrArg (_ * ·) (old_weight S M hi ht ha hb))

theorem pole_cancel {i : K} (hi : i ∈ S) (hd : pole S M i ≠ 0) :
    (first S M * (-i) + second S M * 1)^(S.card+1) / (∏ j ∈ S, pole S M j) =
    pole S M i ^ S.card / (∏ j ∈ S.erase i, pole S M j) := by
  rw [show first S M * (-i) + second S M * 1 = pole S M i by unfold pole;ring,
    ← prod_erase_mul S (pole S M) hi,pow_succ, mul_div_mul_right _ _ hd]

#print axioms mass_div
#print axioms moments
#print axioms numerator
#print axioms old_weight
#print axioms new_weight
#print axioms decomposition
#print axioms pole_cancel
end
end Erdos1107.Norm
