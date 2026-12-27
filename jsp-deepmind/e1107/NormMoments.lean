import NormWeights
import Mathlib.Algebra.Polynomial.Taylor

/-! BL：二元正定型的半阶幂。偶阶固定节点式和奇阶移动节点式。 -/
namespace Erdos1107.Norm
noncomputable section
open Finset Polynomial Lagrange
variable {K : Type*} [Field K]

def moment (k : ℕ) (s t : K) : K[X] →ₗ[K] K :=
  ∑ j ∈ range (k+1), ((k.choose j : K) * t^j / ((2*k).choose (2*j) : K)) •
    ((lcoeff K (2*j)).comp (taylor s))

theorem moment_apply (k : ℕ) (s t : K) (f : K[X]) :
    moment k s t f = ∑ j ∈ range (k+1), ((k.choose j : K) * t^j /
      ((2*k).choose (2*j) : K)) * (taylor s f).coeff (2*j) := by
  simp only [moment, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.comp_apply,lcoeff_apply]

theorem center_even (s t : K) {k h : ℕ} (hh : h ≤ k) :
    moment k s t ((X-C s)^(2*h)) = (k.choose h : K) * t^h /
      ((2*k).choose (2*h) : K) := by
  rw [moment_apply,taylor_pow,taylor_X_sub_C,sum_eq_single_of_mem h (mem_range.mpr (Nat.lt_succ_of_le hh))]
  · rw [coeff_X_pow,ite_eq_left rfl,mul_one]
  intro j _ hj
  rw [coeff_X_pow,ite_eq_right (by omega),mul_zero]

theorem center_odd (s t : K) (k h : ℕ) :
    moment k s t ((X-C s)^(2*h+1)) = 0 := by
  rw [moment_apply,taylor_pow,taylor_X_sub_C]
  exact sum_eq_zero fun j _ => by rw [coeff_X_pow, ite_eq_right (by omega),mul_zero]

theorem pencil_coeff (x y : K) {d j : ℕ} (hj : j ≤ d) :
    (pencil x y d).coeff j = y^j * x^(d-j) * (d.choose j : K) := by
  have aux (a : ℕ) : ((C y*X)^a*C x^(d-a)*(d.choose a : K[X])).coeff j =
      y^a * x^(d-a) * (d.choose a : K) * (if j = a then 1 else 0) := by
    rw [mul_pow,← coeff_X_pow,← coeff_C_mul (a:=y^a*x^(d-a)*(d.choose a : K)),
      map_mul,map_mul,map_pow,map_pow,map_natCast]
    ring_nf
  rw [pencil,add_comm,add_pow,finsetSum_coeff,
    sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le hj))]
  · rw [aux,ite_eq_left rfl,mul_one]
  intro a _ ha
  rw [aux,ite_eq_right ha.symm,mul_zero]

theorem translate (s x y : K) (d : ℕ) :
    taylor s (pencil x y d) = pencil (x+s*y) y d := by
  rw [pencil,taylor_pow,map_add,taylor_mul,taylor_X,taylor_C,taylor_C,
     pencil,map_add,map_mul]
  ring

theorem norm_power [CharZero K] (s t x y : K) (k : ℕ) :
    moment k s t (pencil x y (2*k)) = ((x+s*y)^2+t*y^2)^k := by
  rw [moment_apply,translate,add_comm ((x+s*y)^2),add_pow]
  refine sum_congr rfl fun j hj => ?_
  have hj' : 2*j ≤ 2*k := Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (mem_range.mp hj))
  have hn : ((2*k).choose (2*j) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hj').ne'
  rw [pencil_coeff _ _ hj', ← Nat.mul_sub,pow_mul,pow_mul,mul_pow]
  field_simp

variable [DecidableEq K] [CharZero K] (S : Finset K)

theorem even {k : ℕ} (hc : S.card = 2*k) (s t x y : K) :
    ((x+s*y)^2+t*y^2)^k =
      (∑ i ∈ S, (x+y*i)^(2*k) * (moment k s t (nodes (S.erase i)) /
        (nodes (S.erase i)).eval i)) + y^(2*k)*moment k s t (nodes S) := by
  rw [← norm_power,fixed S _ (pencil x y (2*k)) (by rw [hc]; exact pencil_deg ..),
    hc,pencil_coeff _ _ le_rfl,Nat.sub_self,pow_zero,mul_one,Nat.choose_self,
    Nat.cast_one,mul_one]
  refine congrArg (· + _) (sum_congr rfl fun i hi => ?_)
  rw [mass_div S _ hi,pencil,eval_pow,eval_add,eval_C,eval_mul,eval_C,eval_X]

theorem odd {k : ℕ} (hc : S.card + 1 = 2*k) (s t x y : K)
    (ha : first S (moment k s t) ≠ 0) (hd : ∀ i ∈ S, pole S (moment k s t) i ≠ 0) :
    let M := moment k s t
    ((x+s*y)^2+t*y^2)^k =
      (first S M*x+second S M*y)^(2*k) / (∏ i ∈ S, pole S M i) +
      ∑ i ∈ S, (x+y*i)^(2*k) * (num S M i / (pole S M i * (nodes (S.erase i)).eval i)) := by
  have h := decomposition S _ ha hd x y
  rw [hc,norm_power] at h
  exact h

#print axioms center_even
#print axioms center_odd
#print axioms pencil_coeff
#print axioms translate
#print axioms norm_power
#print axioms even
#print axioms odd
end
end Erdos1107.Norm
