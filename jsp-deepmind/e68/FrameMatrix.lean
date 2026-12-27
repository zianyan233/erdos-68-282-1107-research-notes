import FrameRoot
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace E68.Frame
open Matrix Finset
set_option maxHeartbeats 1200000

abbrev Mat (k : ℕ) := Matrix (Fin (k+1)) (Fin (k+1)) ℤ
def pick (i j : ℕ) : ℤ := if i=j then 1 else 0
def step (k : ℕ) (a p : ℤ) : Mat k := Matrix.of fun i j =>
  if i.val=0 then pick 1 j.val
  else (if i.val=k then pick 1 j.val + p*pick 0 j.val else pick (i.val+1) j.val) -
    a*pick i.val j.val

theorem pick_get {k : ℕ} (M : Mat k) {x : ℕ} (hx : x < k+1) (j : Fin (k+1)) :
    ∑ u : Fin (k+1), pick x u.val * M u j = M ⟨x,hx⟩ j := by
  rw [sum_eq_single (⟨x,hx⟩:Fin (k+1))]
  · simp [pick]
  · intro u _ hu
    have : x ≠ u.val := fun h => hu (Fin.ext h.symm)
    simp [pick,this]
  · simp

theorem step_start {k : ℕ} (hk : 1 ≤ k) (M : Mat k) (a p : ℤ) (j : Fin (k+1)) :
    (step k a p * M) 0 j = M ⟨1,by omega⟩ j := by
  rw [Matrix.mul_apply]
  simp only [step,of_apply,Fin.val_zero,↓reduceIte]
  exact pick_get M (by omega) j

theorem step_mid {k : ℕ} (M : Mat k) (a p : ℤ) (i j : Fin (k+1)) (h1 : 0 < i.val)
    (hi : i.val < k) :
    (step k a p * M) i j = M ⟨i.val+1,by omega⟩ j - a*M i j := by
  rw [Matrix.mul_apply]
  simp only [step,of_apply,h1.ne',hi.ne,↓reduceIte,sub_mul,mul_assoc,sum_sub_distrib,←mul_sum]
  rw [pick_get M (by omega),pick_get M i.isLt]

theorem step_end {k : ℕ} (hk : 1 ≤ k) (M : Mat k) (a p : ℤ) (j : Fin (k+1)) :
    (step k a p * M) (Fin.last k) j = M ⟨1,by omega⟩ j + p*M 0 j - a*M (Fin.last k) j := by
  rw [Matrix.mul_apply]
  simp only [step,of_apply,Fin.val_last,show k ≠ 0 by omega,↓reduceIte,sub_mul,add_mul,mul_assoc,
    sum_sub_distrib,sum_add_distrib,←mul_sum]
  rw [pick_get M (by omega),pick_get M (by omega),pick_get M (by omega)]
  rfl

theorem step_minor (k : ℕ) (a p : ℤ) :
    ((step k a p).submatrix Fin.castSucc Fin.succ).det = 1 := by
  let D := (step k a p).submatrix Fin.castSucc Fin.succ
  have hl : D.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    have hi := i.isLt
    simp only [D,submatrix_apply,step,of_apply,Fin.val_castSucc,Fin.val_succ,pick]
    split_ifs <;> omega
  rw [Matrix.det_of_isLowerTriangular D hl]
  apply prod_eq_one
  intro i _
  have hi := i.isLt
  simp only [D,submatrix_apply,step,of_apply,Fin.val_castSucc,Fin.val_succ,pick]
  split_ifs <;> omega

theorem step_det {k : ℕ} (hk : 1 ≤ k) (a p : ℤ) :
    (step k a p).det = (-1:ℤ)^k*p := by
  rw [Matrix.det_succ_column_zero,sum_eq_single (Fin.last k)]
  · rw [Fin.succAbove_last,step_minor]
    simp [step,pick,show k ≠ 0 by omega]
  · intro i _ hi
    have hh : i.val ≠ k := fun he => hi (Fin.ext he)
    have hz : step k a p i 0 = 0 := by
      simp only [step,of_apply,Fin.val_zero]
      by_cases ht : i.val=0
      · rw [ite_eq_left ht];simp [pick]
      · rw [ite_eq_right ht,ite_eq_right hh]
        unfold pick
        rw [ite_eq_right ht,ite_eq_right (by omega),mul_zero,sub_zero]
    rw [hz,mul_zero,zero_mul]
  · simp

#print axioms step_det
end E68.Frame
