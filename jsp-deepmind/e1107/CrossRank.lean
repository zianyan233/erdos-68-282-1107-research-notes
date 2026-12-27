import NormMoments
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

/-! BO：用 0,1 指示向量及二项式系数抽取给出平方自由乘积的秩下界。 -/
namespace Erdos1107.Cross
noncomputable section
open Finset Polynomial
variable {K : Type*} [Field K] {d k : ℕ}
abbrev Slice (d k : ℕ) := {s : Finset (Fin d) // s.card = k}

def off (S : Slice d k) : Fin d → K := fun i => if i ∈ S.val then 0 else 1
def onSet (S : Slice d k) : Fin d → K := fun i => if i ∈ S.val then 1 else 0

theorem product (S T : Slice d k) (t : K) :
    (∏ i, (off (K:=K) S + t • onSet (K:=K) T) i) = if S=T then t^k else 0 := by
  by_cases h : S=T
  · subst T
    have eq (i : Fin d) : (off (K:=K) S + t • onSet (K:=K) S) i = if i ∈ S.val then t else 1 := by
      by_cases hi : i ∈ S.val <;> simp [off,onSet,hi]
    simp_rw [eq]
    rw [prod_ite_mem,univ_inter,prod_const,S.property,ite_eq_left trivial]
  rw [ite_eq_right h]
  have hn : ¬S.val ⊆ T.val := fun hs => h (Subtype.ext
    (eq_of_subset_of_card_le hs (by rw [S.property,T.property])))
  obtain ⟨i,hi,ht⟩ := not_subset.mp hn
  exact Finset.prod_eq_zero (mem_univ i) (by simp [off,onSet,hi,ht])

variable {ι : Type*} [Fintype ι] [Infinite K]

theorem coeff (L : ι → (Fin d → K) →ₗ[K] K) (w : ι → K)
    (H : ∀ v, ∑ i, w i * L i v ^ d = ∏ j, v j) (hk : k ≤ d) (S T : Slice d k) :
    ∑ i, w i * (L i (onSet T)^k * L i (off S)^(d-k) * (d.choose k : K)) =
      if S=T then 1 else 0 := by
  have he : ∑ i, C (w i) * Norm.pencil (L i (off S)) (L i (onSet T)) d =
      C (if S=T then (1 : K) else 0) * X^k := by
    apply Polynomial.funext
    intro t
    have hh := H (off (K:=K) S + t • onSet (K:=K) T)
    rw [product] at hh
    simp only [map_add,map_smul,smul_eq_mul,mul_comm t] at hh
    simp only [eval_finsetSum,Norm.pencil,eval_mul,eval_C,eval_pow,eval_add,eval_X]
    rw [hh]
    split <;> simp
  have hc := congrArg (fun p : K[X] => p.coeff k) he
  simpa only [finsetSum_coeff,coeff_C_mul,Norm.pencil_coeff _ _ hk,coeff_X_pow,
    ite_eq_left trivial,ite_eq_left rfl,mul_one] using hc

theorem bound (L : ι → (Fin d → K) →ₗ[K] K) (w : ι → K)
    (H : ∀ v, ∑ i, w i * L i v ^ d = ∏ j, v j) (hk : k ≤ d) :
    d.choose k ≤ Fintype.card ι := by
  let A : Matrix (Slice d k) ι K :=
    Matrix.of fun S i => w i * L i (off S)^(d-k) * (d.choose k : K)
  let B : Matrix ι (Slice d k) K := Matrix.of fun i T => L i (onSet T)^k
  have hm : A * B = 1 := by
    ext S T
    rw [Matrix.one_apply,← coeff L w H hk S T,Matrix.mul_apply]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [A,B,Matrix.of_apply]
    ring
  have hr := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)
  rw [hm,Matrix.rank_one] at hr
  simpa only [Slice,Fintype.card_finset_len,Fintype.card_fin] using hr

theorem impossible (hd : 4 ≤ d) (hc : Fintype.card ι ≤ d+1)
    (L : ι → (Fin d → K) →ₗ[K] K) (w : ι → K)
    (H : ∀ v, ∑ i, w i * L i v ^ d = ∏ j, v j) : False := by
  have h := (bound L w H (k:=2) (by omega)).trans hc
  rw [Nat.choose_two_right] at h
  have : 2*(d+2) ≤ d*(d-1) := by
    have h' : d-1+1=d := by omega
    nlinarith [Nat.mul_le_mul_left (d-1) hd]
  omega

#print axioms product
#print axioms coeff
#print axioms bound
#print axioms impossible
end
end Erdos1107.Cross
