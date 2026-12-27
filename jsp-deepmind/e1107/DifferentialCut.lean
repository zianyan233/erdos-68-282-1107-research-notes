import TopCramer
import Mathlib.Algebra.MvPolynomial.PDeriv
/-! BC：任意项次数、带余因子的梯度判别。本原性只检查最高齐次项。 -/
noncomputable section
namespace Erdos1107.Top
open MvPolynomial Matrix Finset
variable {σ K I : Type*} [Field K] [Fintype I] [DecidableEq I]
local notation "P" => MvPolynomial σ K
local notation "H" => MvPolynomial.homogeneousComponent

theorem partial_le (f : P) (i : σ) {d : ℕ} (h : f.totalDegree ≤ d+1) :
    (pderiv i f).totalDegree ≤ d := by
  apply Finset.sup_le
  intro m hm
  have hn := mem_support_iff.mp hm
  rw [coeff_pderiv] at hn
  have ha : m + Finsupp.single i 1 ∈ f.support := by
    apply mem_support_iff.mpr
    intro hz
    rw [hz,zero_mul] at hn
    exact hn rfl
  have hx : (m + Finsupp.single i 1).degree ≤ d + 1 := (le_totalDegree ha).trans h
  rw [map_add, Finsupp.degree_single] at hx
  exact Nat.le_of_succ_le_succ hx

theorem partial_quotient (f A v : P) (i : σ) {d : ℕ} (ha : A ≠ 0)
    (hm : pderiv i f = A*v) (hf : f.totalDegree ≤ A.totalDegree + d+1) :
    v.totalDegree ≤ d := by
  by_cases hv : v = 0
  · simp [hv]
  have h := partial_le f i hf
  rw [hm,totalDegree_mul_of_isDomain ha hv] at h
  exact Nat.le_of_add_le_add_left h

def jac (v : Option I → I → P) : Matrix I I P := Matrix.of (fun i j => v (some j) i)

theorem gradient (f A : Option I → P) (z : I → σ) (v : Option I → I → P)
    {D d e : ℕ} (hc : e + (Fintype.card I-1)*d < D)
    (hD : (A none).totalDegree = D) (ha : ∀ i, (A i).totalDegree ≤ D)
    (hp : primitive (fun i => H D (A i))) (ha0 : ∀ i, A i ≠ 0)
    (hf : ∀ i, (f i).totalDegree ≤ (A i).totalDegree + d+1)
    (hv : ∀ j i, pderiv (z i) (f j) = A j * v j i)
    (hl : (∑ j, f j).totalDegree ≤ e + 1)
    (hn : ∃ i, pderiv (z i) (∑ j, f j) ≠ 0) :
    (jac v).det = 0 ∧ ∀ j, (jac v).cramer (v none) j = 0 := by
  have hi (i : I) : mix (jac v) (v none) A i = pderiv (z i) (∑ j, f j) := by
    rw [mix_apply,map_sum]
    refine sum_congr rfl fun j _ => ?_
    cases j <;> rw [hv] <;> rfl
  apply vanish (jac v) (v none) A hc hD ha hp
  · intro i j
    exact partial_quotient _ _ _ _ (ha0 _) (hv (some j) i) (hf _)
  · intro i; rw [hi]; exact partial_le _ _ hl
  · simpa only [hi] using hn

/-- 特例：r+1 个 r 次幂的和至多 r−1 次。本式对所有 r≥2 同时成立。
    秩检验只需选恰好 r 个变量，并假设总和在其中有一个非零偏导。 -/
theorem powers (x : Option I → P) (z : I → σ) (r d : ℕ) (hr : r = Fintype.card I)
    (hr2 : 2 ≤ r) (hd : d > 0)
    (hD : ((r:P)*x none^(r-1)).totalDegree = (r-1)*d)
    (ha : ∀ i, ((r:P)*x i^(r-1)).totalDegree ≤ (r-1)*d)
    (hp : primitive (fun i => H ((r-1)*d) ((r:P)*x i^(r-1))))
    (hx : ∀ j, (x j).totalDegree ≤ d)
    (hl : (∑ j, x j ^ r).totalDegree ≤ r-1)
    (hn : ∃ i, pderiv (z i) (∑ j, x j ^ r) ≠ 0) :
    let v := fun j i => pderiv (z i) (x j)
    (jac v).det = 0 ∧ ∀ j, (jac v).cramer (v none) j = 0 := by
  let A := fun j => (r:P)*x j^(r-1)
  let v : Option I → I → P := fun j i => pderiv (z i) (x j)
  have hc : (r-2) + (Fintype.card I-1)*(d-1) < (r-1)*d := by
    rw [← hr]
    calc
      _ < (r-1) + (r-1)*(d-1) := Nat.add_lt_add_right (by omega) _
      _ = _ := by rw [← Nat.mul_one (r-1)] -- 分离一个次数
                  simp only [mul_one]
                  conv_rhs => rhs; rw [show d = 1 + (d-1) by omega]
                  ring
  have hi (i : I) : mix (jac v) (v none) A i = pderiv (z i) (∑ j, x j ^ r) := by
    rw [mix_apply,map_sum]
    refine sum_congr rfl fun j _ => ?_
    cases j <;> rw [pderiv_pow] <;> rfl
  apply vanish (jac v) (v none) A hc hD ha hp
  · intro i j; exact partial_le _ _ ((hx (some j)).trans (by omega))
  · intro i; rw [hi]; exact partial_le _ _ (hl.trans (by omega))
  · simpa only [hi] using hn

#print axioms partial_le
#print axioms partial_quotient
#print axioms gradient
#print axioms powers
end Erdos1107.Top
