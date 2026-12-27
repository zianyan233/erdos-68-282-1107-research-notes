import CurveKernel
import Mathlib.Tactic.Positivity

namespace Erdos1107.Curve
open Finset

theorem low_degree {r d j b : ℕ} (hj : j<r) (hd : r+j ≤ d)
    (hb : r≤b*j) : 3*r ≤ b*d := by
  have h2 : 2≤b := by
    by_contra! h
    have h1 := Nat.mul_le_mul_right j (show b ≤ 1 by omega)
    omega
  have h := Nat.mul_le_mul_left b hd
  rw [Nat.mul_add] at h
  have := Nat.mul_le_mul_right r h2
  omega

theorem odd_balance {r d u v y t : ℚ} (hr : 1≤r) (hd : 0<d)
    (hcount : r*t ≤ 1-u+r*y) (hsize : d*y≤1) (hodd : 2*y≤u+v) (hv : v≤u) :
    r*d*t ≤ d+r-1 := by
  linear_combination d*hcount+(r-1)*hsize+d/2*hodd+d/2*hv

theorem fourth {u v y t : ℚ}
    (hcount : 4*t ≤ 1-u+4*y) (hsize : 9*y≤1) (hodd : 2*y≤u+v) (hv : v≤u) :
    t ≤ 1/3 := by
  have h := odd_balance (by decide : (1:ℚ)≤4) (by decide : (0:ℚ)<9)
    hcount hsize hodd hv
  linarith

private theorem gap (n : ℕ) {v : ℚ} (hv : 0<v) : (1-v)^n ≤ (1+v)^n := by
  calc
    _ ≤ |(1-v)^n| := le_abs_self _
    _ = |1-v|^n := abs_pow _ _
    _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩) _

private theorem step (n : ℕ) {v : ℚ} (hv : 0<v) :
    (1+v)^n+(1-v)^n ≤ (1+v)^(n+1)+(1-v)^(n+1) := by
  rw [pow_succ,pow_succ]
  nlinarith [mul_nonneg hv.le (sub_nonneg.mpr (gap n hv))]

private theorem strict (n : ℕ) {v : ℚ} (hv : 0<v) :
    2 < (1+v)^(n+2)+(1-v)^(n+2) := by
  induction n with
  | zero => norm_num; nlinarith [sq_pos_of_pos hv]
  | succ n ih => exact lt_of_lt_of_le ih (step (n+2) hv)

theorem strict_single {n : ℕ} {v : ℚ} (hn : 2≤n) (hv : v≠0) :
    2 < (1+v)^n+(1-v)^n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rcases lt_or_gt_of_ne hv with hv|hv
  · simpa [Nat.add_comm 2,sub_eq_add_neg,add_comm] using strict m (neg_pos.mpr hv)
  · simpa [Nat.add_comm 2] using strict m hv

/-- 在实正点归一为 c_i(1+v_i t)^d_i；恒和在 t=±1 已排除二次及更高的单根幂。 -/
theorem single_deg {ι : Type} (s : Finset ι) (c v : ι → ℚ) (d : ι → ℕ)
    (hc : ∀ i∈s, 0<c i)
    (hp : ∑ i∈s,c i*(1+v i)^d i = ∑ i∈s,c i)
    (hm : ∑ i∈s,c i*(1-v i)^d i = ∑ i∈s,c i)
    {j : ι} (hj : j∈s) (hv : v j ≠ 0) : d j < 2 := by
  by_contra! h
  have hh : ∑ i∈s, (c i+c i) <
      ∑ i∈s, (c i*(1+v i)^d i + c i*(1-v i)^d i) := by
    apply sum_lt_sum
    · intro i hi
      by_cases hw : v i=0
      · simp [hw]
      by_cases hd : 2≤d i
      · rw [← mul_add]
        nlinarith [mul_lt_mul_of_pos_left (strict_single hd hw) (hc i hi)]
      rcases (show d i=0 ∨ d i=1 by omega) with he|he
      · simp [he]
      · rw [he,pow_one,pow_one]; linarith
    · refine ⟨j,hj,?_⟩
      rw [← mul_add]
      nlinarith [mul_lt_mul_of_pos_left (strict_single h hv) (hc j hj)]
  rw [sum_add_distrib,sum_add_distrib,hp,hm] at hh
  exact (lt_irrefl _) hh

#print axioms low_degree
#print axioms odd_balance
#print axioms fourth
#print axioms strict_single
#print axioms single_deg
end Erdos1107.Curve
