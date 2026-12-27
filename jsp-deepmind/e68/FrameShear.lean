import FrameMinor

namespace E68.Frame
open Matrix Finset
noncomputable section
set_option maxHeartbeats 1350000

def form {k : ℕ} (x : Fin k → ℝ) (b : Fin (k+1) → ℤ) : ℝ :=
  (b 0:ℝ)+∑ j : Fin k, x j*b j.succ

def shear {k : ℕ} (x : Fin k → ℝ) (M : Mat k) : RealSq (k+1) :=
  (M.map (fun a => (a:ℝ))).updateCol 0 (fun i => form x (M i))

theorem shear_det {k : ℕ} (x : Fin k → ℝ) (M : Mat k) : (shear x M).det = M.det := by
  let c : Fin (k+1) → ℝ := Fin.cons 1 x
  have he (i : Fin (k+1)) :
      form x (M i) = ∑ j : Fin (k+1), c j • (M.map fun a => (a:ℝ)) i j := by
    rw [form,Fin.sum_univ_succ]
    simp [c]
  rw [shear,funext he,det_updateCol_sum]
  simp [c,Int.cast_det]

theorem general_bound {k : ℕ} {x : Fin k → ℝ} {M : Mat k} (hM : M.det ≠ 0)
    {b : Fin (k+1) → ℤ} (hb : b ≠ 0) {H B E : ℝ}
    (hh : ∀ i, ∀ j : Fin k, |(M i j.succ:ℝ)| ≤ H)
    (hz : ∀ j : Fin k, |(b j.succ:ℝ)| ≤ B)
    (he : ∀ i, |form x (M i)| ≤ E) :
    1 ≤ |form x b| *(k.factorial*H^k)+k*(E*(k.factorial*(B*H^(k-1)))) := by
  obtain ⟨i,hi⟩ := replace hM hb
  let A := shear x (M.updateRow i b)
  have h1 : (1:ℝ) ≤ |A.det| := by
    rw [show A.det = ((M.updateRow i b).det:ℝ) from shear_det _ _]
    have ha : (1:ℤ) ≤ |(M.updateRow i b).det| := abs_pos.mpr hi
    exact_mod_cast ha
  apply h1.trans
  apply special_bound A i
  · intro j
    unfold A; rw [shear,updateCol_ne
      (Fin.succ_ne_zero _),map_apply,updateRow_self]
    exact hz _
  · intro l hl j
    unfold A
    rw [shear,updateCol_ne (Fin.succ_ne_zero _),map_apply,updateRow_ne hl]
    exact hh _ _
  · intro l hl
    unfold A
    rw [shear,updateCol_self,updateRow_ne hl]
    exact he _
  · unfold A
    rw [shear,updateCol_self,updateRow_self]

#print axioms shear_det
#print axioms general_bound
end
end E68.Frame
