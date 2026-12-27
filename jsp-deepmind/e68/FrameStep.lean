import FrameMatrix
import FrameV
import FrameY

namespace E68.Frame
open Matrix Finset
set_option maxHeartbeats 1400000

def cell (k r s l : ℕ) (j : Fin (k+1)) : ℤ :=
  if j.val=0 then -Y k r s l else v k r (j.val-1) s l

def seed (k r : ℕ) : Mat k := Matrix.of fun i j =>
  if i.val=0 then pick 0 j.val else cell k r 0 (i.val-1) j

def raw (k r t : ℕ) : Mat k := Matrix.of fun i j =>
  if i.val=0 then cell k r t 0 j else cell k r (t+1) (i.val-1) j

theorem seed_det (k r : ℕ) : (seed k r).det = 1 := by
  have hl : (seed k r).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp only [seed,of_apply,cell,pick,v]
    split_ifs <;> omega
  rw [Matrix.det_of_isLowerTriangular _ hl]
  apply prod_eq_one
  intro i _
  simp only [seed,of_apply,cell,pick,v]
  split_ifs <;> omega

theorem cell_inc {k l : ℕ} (hl : l+1 < k) (r t : ℕ) (j : Fin (k+1)) :
    cell k r (t+1) l j =
      cell k r t (l+1) j - ((r:ℤ)+t+1)*cell k r t l j := by
  unfold cell
  split
  · rw [Yinc];ring
  · cases t with
    | zero => simp only [v,ite_eq_left hl];push_cast;ring
    | succ t => rw [v,ite_eq_left hl];push_cast;ring

theorem cell_base {k : ℕ} (hk : 1 ≤ k) (r : ℕ) (j : Fin (k+1)) :
    cell k r 1 (k-1) j =
      cell k r 0 0 j + pick 0 j.val - ((r:ℤ)+1)*cell k r 0 (k-1) j := by
  have h : ¬ k-1+1 < k := by omega
  unfold cell
  split
  · next he =>
    rw [Yinc,Nat.sub_add_cancel hk,Ywrap0 hk,pick,ite_eq_left he.symm]
    push_cast;ring
  · next he =>
    simp only [v,ite_eq_right h,pick,ite_eq_right (Ne.symm he)]
    ring

theorem cell_end {k : ℕ} (hk : 1 ≤ k) (r t : ℕ) (j : Fin (k+1)) :
    cell k r (t+2) (k-1) j =
      cell k r (t+1) 0 j + ((t:ℤ)+1)*cell k r t 0 j -
        ((r:ℤ)+t+2)*cell k r (t+1) (k-1) j := by
  have h : ¬ k-1+1 < k := by omega
  unfold cell
  split
  · rw [Yinc,Nat.sub_add_cancel hk,Ywrap hk]
    push_cast;ring
  · rw [v,ite_eq_right h]

theorem first {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    raw k r 0 = step k ((r:ℤ)+1) 1 * seed k r := by
  ext i j
  by_cases h0 : i.val=0
  · have : i=0 := Fin.ext h0
    rw [this,step_start hk]
    simp [seed,raw]
  by_cases he : i.val=k
  · have : i=Fin.last k := Fin.ext he
    rw [this,step_end hk]
    simpa [raw,seed,show k ≠ 0 by omega] using cell_base hk r j
  · have hl : i.val < k := by omega
    rw [step_mid _ _ _ _ _ (by omega) hl]
    have hi := cell_inc (by omega : i.val-1+1<k) r 0 j
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i.val)] at hi
    simpa only [raw,seed,of_apply,h0,↓reduceIte,Nat.add_sub_cancel,Nat.add_one_ne_zero,
      Nat.cast_zero,add_zero] using hi

theorem advance {k : ℕ} (hk : 1 ≤ k) (r t : ℕ) :
    raw k r (t+1) = step k ((r:ℤ)+t+2) ((t:ℤ)+1) * raw k r t := by
  ext i j
  by_cases h0 : i.val=0
  · have : i=0 := Fin.ext h0
    rw [this,step_start hk]
    simp [raw]
  by_cases he : i.val=k
  · have : i=Fin.last k := Fin.ext he
    rw [this,step_end hk]
    simpa [raw,show k ≠ 0 by omega] using cell_end hk r t j
  · have hl : i.val < k := by omega
    rw [step_mid _ _ _ _ _ (by omega) hl]
    have hi := cell_inc (by omega : i.val-1+1<k) r (t+1) j
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i.val),Nat.cast_succ,
      show (r:ℤ)+(t+1)+1=r+t+2 by ring] at hi
    simpa only [raw,of_apply,h0,↓reduceIte,Nat.add_sub_cancel,Nat.add_one_ne_zero] using hi

theorem raw_det {k : ℕ} (hk : 1 ≤ k) (r t : ℕ) :
    (raw k r t).det = ((-1:ℤ)^k)^(t+1)*t.factorial := by
  induction t with
  | zero => rw [first hk,det_mul,step_det hk,seed_det];simp
  | succ t ih =>
    rw [advance hk,det_mul,step_det hk,ih,pow_succ _ (t+1),Nat.factorial_succ]
    push_cast;ring

#print axioms seed_det
#print axioms first
#print axioms advance
#print axioms raw_det
end E68.Frame
