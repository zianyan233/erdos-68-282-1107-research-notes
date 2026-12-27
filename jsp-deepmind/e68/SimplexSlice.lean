import SimplexMean
/-! 一项是 c Y^j X^α，w=|α|，B=supp(α)。取公共分母 (1-X)^H。
在一个子集上把所有阶乘变量变成 X，形式和就是 qX/(1-X)。 -/
namespace E68.Simplex
open Finset Polynomial
noncomputable section

structure Term (L : ℕ) where
  c : ℚ
  j : ℕ
  w : ℕ
  B : Slice L
  hw : B.card ≤ w
  h0 : B = ∅ → w = 0

variable {L H n q : ℕ} {ι : Type} (s : Finset ι) (a : ι → Term L)

def kernel (H : ℕ) (u : Term L) : R :=
  (1-X)^(H-u.j) * X^(u.w+u.j)

def part (H : ℕ) (u : Term L) (A : Slice L) : R :=
  if u.B ⊆ A then C (u.c * (A.card:ℚ)^u.j) * kernel H u else 0

def aux (H n : ℕ) (u : Term L) : R :=
  C (u.c * (kernel H u).coeff n) * (share u.B * X^u.j)

theorem aux_bound (u : Term L) : (aux H n u).natDegree ≤ n := by
  by_cases h : u.w+u.j ≤ n
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_C,zero_add]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow]
    exact (Nat.add_le_add_right ((share_bound u.B).trans u.hw) _).trans h
  · simp [aux,kernel,coeff_mul_X_pow',h]

theorem aux_count (u : Term L) :
    (L.choose q : ℚ) * (aux H n u).eval (q:ℚ) =
      ∑ A ∈ group L q, (part H u A).coeff n := by
  have e : ∑ A ∈ group L q, (part H u A).coeff n =
      ∑ A ∈ (group L q).filter (u.B ⊆ ·), u.c * (q:ℚ)^u.j * (kernel H u).coeff n := by
    rw [sum_filter]
    refine sum_congr rfl fun A hA => ?_
    have eq := (mem_powersetCard.mp hA).2
    unfold part
    split
    · rw [eq,coeff_C_mul]
    · exact coeff_zero _
  rw [e,sum_const,nsmul_eq_mul,← share_count,aux,eval_mul,eval_C,eval_mul,eval_pow,eval_X]
  ring

def probe (H : ℕ) (A : Slice L) : R := ∑ i ∈ s, part H (a i) A

theorem aux_zero (hn : n ≤ L) (hz : ∀ A, (probe s a H A).coeff n = 0) :
    ∑ i ∈ s, aux H n (a i) = 0 := by
  apply interpolate (L := L)
  · exact natDegree_sum_le_of_forall_le s _ fun i _ => (aux_bound (a i)).trans hn
  · intro t _
    rw [eval_finsetSum,mul_sum]
    simp_rw [aux_count]
    rw [sum_comm]
    apply sum_eq_zero
    intro A _
    simpa only [probe,finsetSum_coeff] using hz A

#print axioms aux_count
#print axioms aux_zero
end
end E68.Simplex
