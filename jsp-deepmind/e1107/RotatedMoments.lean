import QuadMoments

/-! 对单首项恒等式，在主变量 X=t 处重新取展开点。
  不假定 t 比所有原节点的分母更深；允许某个实际线性因子为零。 -/
namespace Erdos1107.RotatedMoments
open Finset Polynomial Erdos1107.Norm
noncomputable section
variable {K : Type*} [Field K]

def shifted (r j : ℕ) (t : K) :=
  (∑ k ∈ range (r+1), t^(k-j) * (k.choose j:K)) / (r.choose j:K)

theorem affine_zero (a b : K) {r j : ℕ} (hj : j < r) :
    b^j * a^(r-j) = a^r * (b/a)^j := by
  by_cases ha : a = 0
  · rw [ha, zero_pow (Nat.sub_ne_zero_of_lt hj), zero_pow (show r ≠ 0 by omega),
      mul_zero,zero_mul]
  rw [div_pow,← mul_div_assoc,eq_div_iff (pow_ne_zero j ha),mul_assoc,
    ← pow_add,Nat.sub_add_cancel hj.le,mul_comm]

theorem remove_leading {r : ℕ} {S : Finset K} {A B D : K → K} (t : K)
    (he : (1:K[X]) = (X + C t)^(r+1) + (1 - (X + C t)) *
      ∑ i ∈ S, C (D i) * pencil (A i) (B i) r) :
    (∑ i ∈ S, C (D i) * pencil (A i) (B i) r) =
      ∑ k ∈ range (r+1), (X + C t)^k := by
  have hz : (1:K[X]) - (X+C t) ≠ 0 := by
    intro h
    have hh := congrArg (fun f : K[X] => f.coeff 1) h
    rw [coeff_sub, coeff_one, coeff_add, coeff_X_one, coeff_C, coeff_zero] at hh
    simp at hh
  apply mul_right_cancel₀ hz
  rw [geom_sum_mul_neg,mul_comm _ (1 - _)]
  exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans he.symm))

variable [CharZero K]

theorem rotate_all {r j : ℕ} {S : Finset K} {A B D : K → K} (t : K) (hj : j ≤ r)
    (ha : ∀ i ∈ S, A i ≠ 0)
    (he : (1:K[X]) = (X + C t)^(r+1) + (1 - (X + C t)) *
      ∑ i ∈ S, C (D i) * pencil (A i) (B i) r) :
    (∑ i ∈ S, (D i * A i ^ r) * (B i / A i) ^ j) = shifted r j t := by
  have hn : (r.choose j : K) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  have h := congrArg (fun f : K[X] => f.coeff j) (remove_leading t he)
  simp only [finsetSum_coeff, coeff_C_mul, pencil_coeff _ _ hj, coeff_X_add_C_pow] at h
  rw [shifted, eq_div_iff hn, ← h, Finset.sum_mul]
  refine sum_congr rfl (fun i hi => ?_)
  have hf : B i ^ j * A i ^ (r-j) = A i ^ r * (B i / A i) ^ j := by
    rw [div_pow,← mul_div_assoc,eq_div_iff (pow_ne_zero j (ha i hi)),mul_assoc,
      ← pow_add,Nat.sub_add_cancel hj,mul_comm]
  rw [hf]
  ring

theorem rotate {r j : ℕ} {S : Finset K} {A B D : K → K} (t : K) (hj : j < r)
    (he : (1:K[X]) = (X + C t)^(r+1) + (1 - (X + C t)) *
      ∑ i ∈ S, C (D i) * pencil (A i) (B i) r) :
    (∑ i ∈ S, (D i * A i ^ r) * (B i / A i) ^ j) = shifted r j t := by
  have hn : (r.choose j : K) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj.le).ne'
  have h := congrArg (fun f : K[X] => f.coeff j) (remove_leading t he)
  simp only [finsetSum_coeff, coeff_C_mul, pencil_coeff _ _ hj.le,
    coeff_X_add_C_pow] at h
  rw [shifted, eq_div_iff hn, ← h, Finset.sum_mul]
  refine sum_congr rfl (fun i _ => ?_)
  rw [affine_zero _ _ hj]
  ring

#print axioms affine_zero
#print axioms remove_leading
#print axioms rotate_all
#print axioms rotate
end
end Erdos1107.RotatedMoments
