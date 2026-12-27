import FrameStep

namespace E68.Frame
open Matrix Finset
set_option maxHeartbeats 1250000

def sIdx {k : ℕ} (t : ℕ) (i : Fin (k+1)) := if i.val=0 then t else t+1

theorem raw_first {k : ℕ} (r t : ℕ) (i : Fin (k+1)) :
    raw k r t i 0 = -Y k r (sIdx t i) (i.val-1) := by
  by_cases h : i.val=0 <;> simp only [raw,of_apply,cell,sIdx,h,Fin.val_zero,
    ↓reduceIte,Nat.zero_sub]

theorem raw_inner {k : ℕ} (r t : ℕ) (i : Fin (k+1)) (j : Fin k) :
    raw k r t i j.succ = v k r j.val (sIdx t i) (i.val-1) := by
  by_cases h : i.val=0 <;> simp only [raw,of_apply,cell,sIdx,h,Fin.val_succ,
    ↓reduceIte,Nat.zero_sub,Nat.add_one_ne_zero,Nat.add_sub_cancel]

def scl {k : ℕ} (x : ℤ) (A : Mat k) : Mat k :=
  A.updateCol 0 (x • fun i => A i 0)

theorem scl_det {k : ℕ} (x : ℤ) (A : Mat k) :
    (scl x A).det = x*A.det := by
  rw [scl,det_updateCol_smul,updateCol_eq_self]

def unitB (k r t : ℕ) : Mat k :=
  (raw k r t).updateCol 0 (fun i => raw k r t i 0 / (t.factorial:ℤ))

theorem unitB_eq (k r t : ℕ) :
    scl (t.factorial:ℤ) (unitB k r t) = raw k r t := by
  ext i j
  by_cases h : j=0
  · subst j
    rw [scl,updateCol_self,Pi.smul_apply,smul_eq_mul,unitB,updateCol_self]
    apply Int.mul_ediv_cancel'
    rw [raw_first,dvd_neg]
    exact Ydvd (by unfold sIdx;split <;> omega) _ _ _
  · rw [scl,updateCol_ne h,unitB,updateCol_ne h]

theorem unitB_det {k : ℕ} (hk : 1 ≤ k) (r t : ℕ) :
    (unitB k r t).det = ((-1:ℤ)^k)^(t+1) := by
  apply mul_left_cancel₀ (by positivity : (t.factorial:ℤ) ≠ 0)
  rw [←scl_det,unitB_eq,raw_det hk,mul_comm]

theorem unitB_hgt {k : ℕ} (r t : ℕ) (i : Fin (k+1)) (j : Fin k) :
    |unitB k r t i j.succ| ≤ (cost r (t+1):ℤ) := by
  rw [unitB,updateCol_ne (Fin.succ_ne_zero _),raw_inner]
  apply (v_bound _ _ _ _ _).trans
  unfold sIdx
  split
  · have h : cost r t ≤ cost r (t+1) := by
      rw [cost]
      apply le_mul_of_one_le_left (Nat.zero_le _)
      omega
    exact_mod_cast h
  · exact le_rfl

#print axioms unitB_det
#print axioms unitB_hgt
end E68.Frame
