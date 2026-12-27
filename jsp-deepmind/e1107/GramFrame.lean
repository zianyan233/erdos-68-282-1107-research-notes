import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! AL/AN：精确的抽样方差与张成性，不附加解析公理。 -/
noncomputable section
namespace Erdos1107.Frame
open Finset
variable {Z I T : Type*} [Fintype Z] [Fintype I] [Fintype T]

def inner (x y : I → ℝ) := ∑ i, x i * y i

def sq (x : I → ℝ) := ∑ i, x i ^ 2

def form (v : Z → I → ℝ) (w : Z → ℝ) (i j : I) := ∑ z, w z * (v z i * v z j)

def size (M : I → I → ℝ) := ∑ i, sq (M i)

lemma sq_pos {x : I → ℝ} (h : x ≠ 0) : 0 < sq x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩

lemma cs (x y : I → ℝ) : inner x y ^ 2 ≤ sq x * sq y :=
  sum_mul_sq_le_sq_mul_sq univ x y

lemma form_action (v : Z → I → ℝ) (w : Z → ℝ) (x : I → ℝ) (i : I) :
    inner (form v w i) x = ∑ z, w z * v z i * inner (v z) x := by
  unfold inner form
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun z _ => sum_congr rfl (fun j _ => ?_))
  ring

lemma expansion (a b : Z → ℝ) : (∑ z, a z * b z)^2 =
    ∑ z, ∑ y, a z * a y * (b z * b y) := by
  rw [pow_two, sum_mul_sum]
  refine sum_congr rfl (fun z _ => sum_congr rfl (fun y _ => ?_))
  ring

lemma square_form (v : Z → I → ℝ) (w : Z → ℝ) :
    size (form v w) = ∑ z, ∑ y, w z * w y * inner (v z) (v y)^2 := by
  have row (i : I) : sq (form v w i) =
      ∑ z, ∑ y, w z * w y * (v z i * v y i) * inner (v z) (v y) := by
    unfold sq form
    simp_rw [expansion]
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    unfold inner
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  unfold size
  simp_rw [row]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← sum_mul, ← mul_sum]
  unfold inner
  ring

theorem variance (v : Z → I → ℝ) (w : T → Z → ℝ) :
    ∑ t, size (form v (w t)) =
       ∑ z, ∑ y, (∑ t, w t z * w t y) * inner (v z) (v y)^2 := by
  simp_rw [square_form]
  rw [sum_comm]
  refine sum_congr rfl (fun z _ => ?_)
  rw [sum_comm]
  exact sum_congr rfl (fun y _ => (sum_mul _ _ _).symm)

def tight (v : Z → I → ℝ) : Prop := ∀ (x : I → ℝ) (i : I),
    ∑ z, v z i * inner (v z) x = x i

/-- 归一化抽样误差的 Frobenius 平方范数小于 1，则无非零正交向量。 -/
theorem no_kernel {v : Z → I → ℝ} (hv : tight v) {w : Z → ℝ}
    (hw : size (form v (fun z => w z - 1)) < 1)
    (x : I → ℝ) (hx : ∀ z, w z ≠ 0 → inner (v z) x = 0) : x=0 := by
  let M := form v (fun z => w z - 1)
  have he (i : I) : inner (M i) x = -x i := by
    rw [show M = _ from rfl, form_action, ← hv x i, ← sum_neg_distrib]
    refine sum_congr rfl (fun z _ => ?_)
    by_cases hz : w z=0
    · rw [hz]; ring
    · simp [hx z hz]
  by_contra hn
  have h : sq x ≤ size M * sq x := by
    unfold size
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    have h' := cs (M i) x
    rwa [he,neg_sq] at h'
  exact (not_le_of_gt (show size M * sq x < sq x by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hw (sq_pos hn))) h

#print axioms variance
#print axioms no_kernel
end Erdos1107.Frame
