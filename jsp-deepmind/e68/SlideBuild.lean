import SlideEGF
import Mathlib.Data.Nat.Choose.Bounds
namespace E68.Slide
open Finset E68.Coupled Polynomial
noncomputable section
set_option maxHeartbeats 1450000

abbrev Slot (K r : ℕ) := Key K × Fin (r+1)
variable {K n r : ℕ} {u : ℕ → ℕ}

def build (v : Slot K r → ℤ) : Row (Key K) := fun a =>
  ∑ i : Fin (r+1), C ((v (a,i):ℚ) / i.val.factorial) * X^i.val

theorem built (v : Slot K r → ℤ) (a : Key K) : (build v a).natDegree ≤ r := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_mul_le.trans
  rw [natDegree_C,natDegree_X_pow,zero_add]
  exact Nat.le_of_lt_succ i.isLt

theorem entry (v : Slot K r → ℤ) (a : Key K) (j : Fin (r+1)) :
    (build v a).coeff j.val = (v (a,j):ℚ) / j.val.factorial := by
  rw [build,finsetSum_coeff,sum_eq_single_of_mem j (mem_univ _)]
  · simp
  intro i _ hi
  have h : i.val ≠ j.val := fun he => hi (Fin.ext he)
  simp [coeff_X_pow,h.symm]

theorem build_ne {v : Slot K r → ℤ} (h : v ≠ 0) : build v ≠ 0 := by
  intro hz
  apply h
  funext x
  obtain ⟨a,j⟩ := x
  have he := entry v a j
  simpa [hz,Nat.factorial_ne_zero] using he.symm

def weight (u : ℕ → ℕ) (t : ℕ) (x : Slot K r) :=
  (t.choose x.2.val:ℚ) * eg u x.1 (t-x.2.val)

theorem build_one (c : ℤ) (u : ℕ → ℕ) (t j : ℕ) (a : Key K) :
    (t.factorial:ℚ)*PowerSeries.coeff t
      ((↑(C ((c:ℚ)/j.factorial)*X^j : Poly):Series)*cutG u a) =
    c*((t.choose j:ℚ)*eg u a (t-j)) := by
  rw [Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_pow,Polynomial.coe_X,
    mul_assoc,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul']
  by_cases hj : j ≤ t
  · rw [ite_eq_left hj,eg,←Nat.choose_mul_factorial_mul_factorial hj]
    push_cast
    have hp : (j.factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    field_simp
  · simp [hj,Nat.choose_eq_zero_of_lt (not_le.mp hj)]

theorem build_coeff (u : ℕ → ℕ) (v : Slot K r → ℤ) (t : ℕ) :
    (t.factorial:ℚ) * PowerSeries.coeff t (jet (cutG u) (build v)) =
      ∑ x, (v x:ℚ)*weight u t x := by
  rw [jet,Fintype.sum_prod_type,map_sum,mul_sum]
  refine sum_congr rfl ?_
  intro a _
  rw [build,coe_sum,Finset.sum_mul,map_sum,mul_sum]
  exact sum_congr rfl fun j _ => build_one (v (a,j)) u t j.val a

theorem weight_bounds (hu : Fits u K n) (hp : 0 < K) (t : ℕ) (x : Slot K r) :
    0 ≤ weight u t x ∧ weight u t x ≤ (K:ℚ)^n * (2*(K:ℚ))^t := by
  have h := eg_bounds hu hp x.1 (t-x.2.val)
  refine ⟨mul_nonneg (Nat.cast_nonneg _) h.1,?_⟩
  apply (mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg (t.choose x.2.val))).trans
  rw [mul_pow,mul_left_comm ((K:ℚ)^n) (2^t),←pow_add]
  exact_mod_cast Nat.mul_le_mul (Nat.choose_le_two_pow t x.2.val)
    (Nat.pow_le_pow_right hp (by omega : n + (t-x.2.val) ≤ n+t))

#print axioms build_coeff
#print axioms weight_bounds
end
end E68.Slide
