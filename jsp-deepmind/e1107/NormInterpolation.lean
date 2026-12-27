import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! BL：任意次数的加权插值，固定无穷节点及有理移动节点。 -/
namespace Erdos1107.Norm
noncomputable section
open Finset Polynomial Lagrange
variable {K : Type*} [Field K] [DecidableEq K] (S : Finset K) (M : K[X] →ₗ[K] K)

def nodes := nodal S id
def mass (i : K) := M (Lagrange.basis S id i)

theorem fixed (f : K[X]) (hf : f.natDegree ≤ S.card) :
    M f = (∑ i ∈ S, f.eval i * mass S M i) + f.coeff S.card * M (nodes S) := by
  let g := nodes S
  let R := f-C (f.coeff S.card)*g
  have hg : g.natDegree = S.card := natDegree_nodal
  have hg' : g.Monic := nodal_monic
  have hdeg : R.degree < (S.card : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro n hn
    dsimp only [R]
    rw [coeff_sub,coeff_C_mul]
    rcases eq_or_lt_of_le hn with h|h
    · subst n
      rw [show g.coeff S.card = 1 by rw [← hg];exact hg'.coeff_natDegree,mul_one,sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (hf.trans_lt h),
        coeff_eq_zero_of_natDegree_lt (hg.trans_lt h),mul_zero,sub_zero]
  have h := eq_interpolate (Set.injOn_id (↑S : Set K)) hdeg
  rw [interpolate_apply] at h
  have hr (i : K) (hi : i ∈ S) : R.eval (id i) = f.eval i := by
    dsimp only [R]
    rw [eval_sub,eval_C_mul,show eval (id i) g = 0 from eval_nodal_at_node hi,mul_zero,sub_zero]
    rfl
  have hh := congrArg M h
  conv_lhs at hh => rw [show R=f-C (f.coeff S.card)*g from rfl,
    map_sub,←smul_eq_C_mul,map_smul,smul_eq_mul]
  rw [map_sum] at hh
  apply sub_eq_iff_eq_add.mp
  refine hh.trans (sum_congr rfl ?_)
  intro i hi
  rw [hr i hi,← smul_eq_C_mul,map_smul,smul_eq_mul]
  rfl

theorem insert_node {t : K} (ht : t ∉ S) :
    nodes (insert t S) = X*nodes S - C t * nodes S := by
  unfold nodes
  rw [nodal_eq,nodal_eq,prod_insert ht,sub_mul]
  rfl

theorem move {t : K} (ht : t ∉ S) (hM : M (X*nodes S) = t*M (nodes S))
    (f : K[X]) (hf : f.natDegree ≤ S.card+1) :
    M f = f.eval t * mass (insert t S) M t + ∑ i ∈ S, f.eval i * mass (insert t S) M i := by
  have hg : M (nodes (insert t S))=0 := by
    rw [insert_node S ht,map_sub,← smul_eq_C_mul,map_smul,smul_eq_mul,hM,sub_self]
  rw [fixed (insert t S) M f (by rwa [card_insert_of_notMem ht]),hg,mul_zero,add_zero,sum_insert ht]

theorem movable (h : M (nodes S) ≠ 0) (ht : M (X * nodes S) / M (nodes S) ∉ S)
    (f : K[X]) (hf : f.natDegree ≤ S.card+1) :
    let t := M (X * nodes S) / M (nodes S)
    M f = f.eval t * mass (insert t S) M t + ∑ i ∈ S, f.eval i * mass (insert t S) M i :=
  move S M ht (div_mul_cancel₀ _ h).symm f hf

def pencil (x y : K) (d : ℕ) := (C x+C y*X)^d

omit [DecidableEq K] in
lemma pencil_deg (x y : K) (d : ℕ) : (pencil x y d).natDegree ≤ d := by
  have h : (C x+C y*X).natDegree ≤ 1 := by
    apply le_trans (natDegree_add_le ..)
    exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  exact le_trans natDegree_pow_le ((Nat.mul_le_mul_left _ h).trans (Nat.mul_one d).le)

theorem power {t : K} (ht : t ∉ S) (hM : M (X*nodes S) = t*M (nodes S))
    (x y : K) :
    M (pencil x y (S.card+1)) =
    (x+y*t)^(S.card+1)*mass (insert t S) M t +
    ∑ i ∈ S, (x+y*i)^(S.card+1) * mass (insert t S) M i := by
  simpa only [pencil,eval_pow,eval_add,eval_C,eval_mul,eval_X] using
    move S M ht hM (pencil x y _) (pencil_deg x y (S.card+1))

#print axioms fixed
#print axioms insert_node
#print axioms move
#print axioms movable
#print axioms power
end
end Erdos1107.Norm
