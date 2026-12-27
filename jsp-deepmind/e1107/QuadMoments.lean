import NormMoments

/-! 一条矩条件与一个移动节点把 (r+1) 次幂完整分成 r+1 项。 -/
namespace Erdos1107.Quadrature
open Erdos1107.Norm Finset Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def functional (r : ℕ) : K[X] →ₗ[K] K :=
  ∑ j ∈ range (r+1), (((r+1:ℕ):K) / ((r+1-j:ℕ):K)) • (lcoeff K j)

omit [CharZero K] in
theorem values (r : ℕ) (g : K[X]) :
    functional r g =
      ∑ j ∈ range (r+1), ((r+1:ℕ):K) / ((r+1-j:ℕ):K) * g.coeff j := by
  simp only [functional,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,lcoeff_apply]

lemma scale_binomial {r j : ℕ} (h : j ≤ r) :
    ((r+1:ℕ):K) / ((r+1-j:ℕ):K) * (r.choose j:K) = ((r+1).choose j:K) := by
  have hn : ((r+1-j:ℕ):K) ≠ 0 := by exact_mod_cast (show r+1-j ≠ 0 by omega)
  rw [div_mul_eq_mul_div,div_eq_iff hn,mul_comm]
  exact_mod_cast Nat.choose_mul_succ_eq r j

theorem expand (a X : K) (r : ℕ) :
    (X+a)^(r+1) = X^(r+1)+a*functional r (pencil a X r) := by
  rw [values,add_pow,sum_range_succ]
  simp only [Nat.sub_self,pow_zero,mul_one,Nat.choose_self,Nat.cast_one]
  rw [add_comm (∑ _ ∈ _, _),Finset.mul_sum]
  congr 1
  refine sum_congr rfl ?_
  intro j hj
  have h : j ≤ r := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [pencil_coeff a X h,show r+1-j=r-j+1 by omega,pow_succ]
  rw [show r-j+1=r+1-j by omega,← scale_binomial (K:=K) h]
  ring

theorem of_nodes [DecidableEq K] (S : Finset K) (a X : K)
    (h : functional S.card (nodes S) = 0) :
    (X+a)^(S.card+1) = X^(S.card+1) + a*
      ∑ i ∈ S, (a+X*i)^S.card * mass S (functional S.card) i := by
  rw [expand,fixed S _ (pencil a X S.card) (pencil_deg ..),h,mul_zero,add_zero]
  simp only [pencil,eval_pow,eval_add,eval_C,eval_mul,eval_X]

theorem last_node [DecidableEq K] (S : Finset K) (v a X : K)
    (hv : v ∉ S) (h : functional (S.card+1) (Polynomial.X * nodes S) =
      v * functional (S.card+1) (nodes S)) :
    (X+a)^(S.card+2) = X^(S.card+2) + a*
      ∑ i ∈ insert v S, (a+X*i)^(S.card+1) * mass (insert v S) (functional (S.card+1)) i := by
  have hz : functional (insert v S).card (nodes (insert v S)) = 0 := by
    rw [card_insert_of_notMem hv, insert_node S hv, map_sub, ← smul_eq_C_mul,
      map_smul,smul_eq_mul,h,sub_self]
  simpa only [card_insert_of_notMem hv] using of_nodes (insert v S) a X hz

#print axioms values
#print axioms scale_binomial
#print axioms expand
#print axioms of_nodes
#print axioms last_node
end
end Erdos1107.Quadrature
