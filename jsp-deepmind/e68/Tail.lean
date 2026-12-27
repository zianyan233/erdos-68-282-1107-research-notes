import Growth
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum

namespace E68.Hyper
open Nat Finset Filter

/-- 精确照原题取实数减 1，不把它换成阶乘倒数和。 -/
noncomputable def S : ℝ := ∑' n : ℕ, 1 / ((n+2).factorial - 1 : ℝ)

theorem factorialLower (n : ℕ) : 2^n + 1 ≤ (n+2).factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n.succ+2=n+2+1 by omega, Nat.factorial_succ (n+2), pow_succ]
    have hh := Nat.mul_le_mul (by omega : 2 ≤ n+2+1) ih
    omega

theorem originalSummable :
    Summable (fun n : ℕ => 1 / ((n+2).factorial - 1 : ℝ)) := by
  have hh : ∀ n : ℕ, (2:ℝ)^n ≤ ((n+2).factorial:ℝ) - 1 := by
    intro n
    rw [le_sub_iff_add_le]
    exact_mod_cast factorialLower n
  apply (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).of_nonneg_of_le
  · intro n
    exact one_div_nonneg.mpr (le_trans (by positivity) (hh n))
  · intro n
    rw [div_pow, one_pow]
    exact one_div_le_one_div_of_le (by positivity) (hh n)

noncomputable def base (i : ℕ × ℕ) : ℝ :=
  1 / (((i.1+2).factorial:ℝ) ^ (i.2+1))

theorem baseNonneg : 0 ≤ base := by
  intro i
  change 0 ≤ base i
  unfold base
  positivity

theorem row (n : ℕ) :
    HasSum (fun k : ℕ => base (n,k)) (1 / ((n+2).factorial - 1 : ℝ)) := by
  let a : ℝ := (n+2).factorial
  have ha : 1 < a := by
    have hh : 1 < (n+2).factorial := by
      have := Nat.self_le_factorial (n+2)
      omega
    unfold a
    exact_mod_cast hh
  have hr := hasSum_geometric_of_lt_one (by positivity : 0 ≤ a⁻¹) (inv_lt_one_of_one_lt₀ ha)
  have he : a⁻¹ * (1 - a⁻¹)⁻¹ = 1 / (a - 1) := by
    have ha' : 0 < a := by linarith
    have hb : 0 < a-1 := by linarith
    field_simp
  change HasSum (fun k : ℕ => base (n,k)) (1 / (a - 1))
  rw [← he]
  apply (hr.mul_left a⁻¹).congr_fun
  intro k
  change 1 / (a ^ (k+1)) = a⁻¹ * (a⁻¹)^k
  rw [one_div, ← inv_pow, _root_.pow_succ, mul_comm]

theorem baseSummable : Summable base := by
  apply (summable_prod_of_nonneg baseNonneg).mpr
  refine ⟨fun n => (row n).summable, ?_⟩
  simpa only [fun n => (row n).tsum_eq] using originalSummable

theorem total : ∑' i, base i = S := by
  rw [baseSummable.tsum_prod]
  exact tsum_congr (fun n => (row n).tsum_eq)

def unshift (i : ℕ × ℕ) := (i.1-2, i.2-1)

theorem finiteLower {s : Finset (ℕ × ℕ)} (h : ∀ i ∈ s, 2 ≤ i.1 ∧ 1 ≤ i.2) :
    ((∑ i ∈ s, atom i : ℚ) : ℝ) ≤ S := by
  have hinj : Set.InjOn unshift (s : Set (ℕ × ℕ)) := by
    rintro ⟨n,k⟩ hi ⟨m,l⟩ hj he
    have hi' := h _ hi
    have hj' := h _ hj
    simp only [unshift, Prod.mk.injEq] at hi' hj' he ⊢
    omega
  have he : (∑ i ∈ s.image unshift, base i) = ((∑ i ∈ s, atom i : ℚ):ℝ) := by
    rw [Finset.sum_image hinj, Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hh := h i hi
    simp [base, unshift, atom, Nat.sub_add_cancel hh.1, Nat.sub_add_cancel hh.2, one_div]
  rw [← he, ← total]
  exact baseSummable.sum_le_tsum _ (fun i _ => baseNonneg i)

theorem missingAtom {X : ℕ} (hx : 0 < X) :
    1 / (2*(X:ℝ)) ≤ S - (front X:ℝ) := by
  let k := Nat.log 2 X + 1
  have hhigh : X < 2^k := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
  have hlow : 2^k ≤ 2*X := by
    unfold k
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hx.ne')
  have hmiss : (2,k) ∉ grid X := by
    intro h
    have hu := (mem_grid.mp h).2.2
    rw [Nat.factorial_two] at hu
    omega
  have h := finiteLower (s:=insert (2,k) (grid X)) (by
    rintro ⟨n,j⟩ hi
    rcases Finset.mem_insert.mp hi with he | hg
    · cases he
      exact ⟨le_rfl, by unfold k; omega⟩
    · exact ⟨(mem_grid.mp hg).1, (mem_grid.mp hg).2.1⟩)
  rw [Finset.sum_insert hmiss, Rat.cast_add] at h
  have hz : (atom (2,k):ℝ) = 1 / (2:ℝ)^k := by simp [atom, one_div]
  rw [hz] at h
  apply le_sub_iff_add_le.mpr
  exact le_trans (add_le_add_left (one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^k)
    (show (2:ℝ)^k ≤ 2*X by exact_mod_cast hlow)) _) h

/-- 用精确双曲截断的既约分母去清原题正尾，结果反而超过任意固定幂。 -/
theorem clearedTail (c : ℕ) : ∀ᶠ X : ℕ in atTop,
    (X:ℝ)^c < ((front X).den:ℝ) * (S - (front X:ℝ)) := by
  filter_upwards [superPolynomial (c+2), eventually_ge_atTop 2] with X hb hx
  have hx' : (2:ℝ) ≤ X := by exact_mod_cast hx
  have hh : (X:ℝ)^c * (2*X) < ((front X).den:ℝ) := by
    apply lt_of_le_of_lt _ (show (X:ℝ)^(c+2) < ((front X).den:ℝ) by exact_mod_cast hb)
    rw [pow_add, pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx' (by positivity)) (by positivity)
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (missingAtom (show 0 < X by omega))
    (Nat.cast_nonneg (front X).den))
  rw [← mul_div_assoc, mul_one]
  exact (lt_div_iff₀ (by positivity)).mpr hh

#print axioms originalSummable
#print axioms total
#print axioms missingAtom
#print axioms clearedTail
end E68.Hyper
