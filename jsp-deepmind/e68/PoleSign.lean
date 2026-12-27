import Poles
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! 缺一阶 Hankel 证书的符号。这里没有用复对称矩阵的错误正定性。 -/
namespace E68.Poles
open Polynomial Finset
noncomputable section
variable {s : Finset ℕ}

def NN (f : ℚ[X]) := ∀ k, 0 ≤ f.coeff k
theorem nnMul {f g : ℚ[X]} (hf : NN f) (hg : NN g) : NN (f*g) := by
  intro k
  rw [coeff_mul]
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (hf x.1) (hg x.2))

theorem nnSum {ι : Type*} (s : Finset ι) (f : ι → ℚ[X])
    (h : ∀ i ∈ s, NN (f i)) : NN (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro k; simp
  | @insert a s ha ih =>
    intro k
    rw [sum_insert ha, coeff_add]
    exact add_nonneg (h a (mem_insert_self _ _) k)
      (ih (fun i hi => h i (mem_insert_of_mem hi)) k)

theorem nnProd {ι : Type*} (s : Finset ι) (f : ι → ℚ[X])
    (h : ∀ i ∈ s, NN (f i)) : NN (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    simp only [prod_empty, coeff_one]
    split <;> norm_num
  | @insert a s ha ih =>
    rw [prod_insert ha]
    exact nnMul (h a (mem_insert_self _ _))
      (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem nnConst {c : ℚ} (hc : 0 ≤ c) : NN (C c) := by
  intro k
  rw [coeff_C]
  split <;> simp [hc]

theorem nnSeries (i j : ℕ) : NN (series i j) := by
  apply nnSum
  intro t _
  rw [← pow_mul, ← map_pow]
  apply nnMul _ (nnConst (pow_nonneg (ap j).le _))
  intro k
  rw [coeff_X_pow]
  split <;> norm_num

theorem nnUSq (s : Finset ℕ) (i : ℕ) : NN (U s i ^ 2) := by
  rw [U, ← prod_pow]
  apply nnProd
  intro j _
  rw [U1, mul_pow, ← map_pow, pow_two (series i j)]
  exact nnMul (nnConst (sq_nonneg _)) (nnMul (nnSeries _ _) (nnSeries _ _))

theorem Lconst {i : ℕ} (hi : 2 ≤ i) (c : ℚ) (f : ℚ[X]) :
    L i (C c * f) = c * L i f := by
  rw [L, redC hi, eval_mul, eval_C, L]

theorem Lsum {ι : Type*} {i : ℕ} (hi : 2 ≤ i) (t : Finset ι) (f : ι → ℚ[X]) :
    L i (∑ k ∈ t, f k) = ∑ k ∈ t, L i (f k) := by
  rw [L, redSum hi, eval_finsetSum]
  rfl

theorem monoW {i : ℕ} (hi : 2 ≤ i) (k t : ℕ) (c : ℚ) :
    L i (C c * X^k * W i t) =
      (c * (a i ^ t)⁻¹) * a i ^ ((k+(i-1)*t)/i) := by
  have he : C c * X^k * W i t = C (c * (a i^t)⁻¹) * X^(k+(i-1)*t) := by
    rw [W, map_mul, pow_add]
    ring
  rw [he, Lconst hi, LX hi]

theorem nonnegEval {i : ℕ} (hi : 2 ≤ i) (t : ℕ) {f : ℚ[X]} (hf : NN f) :
    eval 0 f ≤ L i (f * W i t) := by
  rw [← coeff_zero_eq_eval_zero]
  have he : L i (f * W i t) =
      ∑ k ∈ range (f.natDegree + 1), L i (C (f.coeff k) * X^k * W i t) := by
    rw [← Lsum hi, ← Finset.sum_mul, ← as_sum_range_C_mul_X_pow]
  rw [he]
  have h0 : ∀ k ∈ range (f.natDegree + 1), 0 ≤ L i (C (f.coeff k) * X^k * W i t) := by
    intro k _
    rw [monoW hi]
    exact mul_nonneg (mul_nonneg (hf k) (inv_nonneg.mpr (pow_nonneg (ap i).le _)))
      (pow_nonneg (ap i).le _)
  apply le_trans _ (Finset.single_le_sum h0 (mem_range.mpr (by omega : 0 < f.natDegree+1)))
  rw [monoW hi, zero_add, mul_assoc]
  have hk : (i-1)*t/i ≤ t := Nat.div_le_of_le_mul
    (Nat.mul_le_mul_right t (Nat.sub_le i 1))
  have ha := pow_le_pow_of_le_one (ap i).le (a1 hi).le hk
  have hp : 1 ≤ (a i ^ t)⁻¹ * a i ^ ((i-1)*t/i) := by
    rw [le_inv_mul_iff₀ (pow_pos (ap i) t), mul_one]
    exact ha
  exact le_mul_of_one_le_right (hf 0) hp

theorem evalSeries {i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) :
    eval 0 (series i j) = a j ^ (i-1) := by
  rw [series, eval_finsetSum, Finset.sum_eq_single_of_mem 0
    (mem_range.mpr (by omega : 0 < i))]
  · simp
  · intro t _ ht
    simp [zero_pow (by omega : j ≠ 0), zero_pow ht]

theorem evalU1 {i j : ℕ} (hj : 2 ≤ j) (hji : j < i) :
    A j ^ 2 ≤ eval 0 (U1 i j) ^ 2 := by
  have hp := aSep hj hji
  have ha := ap j
  have hb := Ap j
  have h : A j ≤ -eval 0 (U1 i j) := by
    rw [U1, eval_mul, eval_C, evalSeries (by omega) hj, ← neg_mul,
      ← inv_neg, neg_sub, le_inv_mul_iff₀ (sub_pos.mpr hp)]
    have hh : a j ^ i * A j = a j ^ (i-1) := by
      conv_lhs => rw [show i = i-1+1 by omega, pow_succ, mul_assoc]
      rw [a, inv_mul_cancel₀ hb.ne', mul_one]
    exact (mul_le_mul_of_nonneg_right (sub_le_self _ (pow_pos (ap i) j).le) hb.le).trans hh.le
  simpa only [neg_sq] using pow_le_pow_left₀ hb.le h 2

theorem terminal {l : ℕ} (hs : good s) (_hl : l ∈ s) (hm : ∀ i ∈ s, i ≤ l) :
    (∏ i ∈ s.erase l, d i)^2 ≤ (eval 1 (P s l))^2 * (eval 0 (U s l))^2 := by
  rw [P, U, eval_prod, eval_prod, ← prod_pow, ← prod_pow, ← prod_pow, ← prod_mul_distrib]
  apply Finset.prod_le_prod₀ (fun i _ => sq_nonneg _)
  intro i hi
  obtain ⟨hne, hin⟩ := mem_erase.mp hi
  have hh := evalU1 (hs i hin) (lt_of_le_of_ne (hm i hin) hne)
  have he : d i = eval 1 (H i) * A i := by
    simp only [d, H, eval_sub, eval_pow, eval_X, one_pow, eval_C, a]
    rw [sub_mul, one_mul, inv_mul_cancel₀ (Ap i).ne']
  rw [he, mul_pow]
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

def dual (s : Finset ℕ) (t : ℕ) :=
  glue s (fun i => C (d i * eval 1 (P s i)) * (U s i ^ 2 * W i t))

theorem dualDim (hs : good s) (hn : s.Nonempty) (t : ℕ) : (dual s t).natDegree < dim s :=
  glueDeg hs hn _

theorem dualEval (hs : good s) (t : ℕ) :
    eval 1 (dual s t) =
      ∑ i ∈ s, d i * eval 1 (P s i)^2 * L i (U s i ^ 2 * W i t) := by
  rw [dual, glue, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [eval_mul, redC (hs i hi), eval_mul, eval_C, L]
  ring

theorem dualLower {l : ℕ} (hs : good s) (hl : l ∈ s) (hm : ∀ i ∈ s, i ≤ l) (t : ℕ) :
    d l * (∏ i ∈ s.erase l, d i)^2 ≤ eval 1 (dual s t) := by
  rw [dualEval hs]
  have hL (i : ℕ) (hi : i ∈ s) : (eval 0 (U s i))^2 ≤ L i (U s i ^ 2 * W i t) := by
    simpa only [eval_pow] using nonnegEval (hs i hi) t (nnUSq s i)
  apply le_trans _ (Finset.single_le_sum (fun i hi =>
    mul_nonneg (mul_nonneg (dp (hs i hi)).le (sq_nonneg (eval 1 (P s i))))
      ((sq_nonneg _).trans (hL i hi))) hl)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (dp (hs _ hl)).le
  exact (terminal hs hl hm).trans (mul_le_mul_of_nonneg_left (hL l hl) (sq_nonneg _))

#print axioms nonnegEval
#print axioms dualLower
end
end E68.Poles
