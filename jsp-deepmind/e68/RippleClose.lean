import RippleTrack
import RipplePerm

namespace E68.Ripple
noncomputable section
set_option maxHeartbeats 1100000

variable {n K R : ℕ} [NeZero R]

theorem tuned (hn : 100 ≤ n) (hR : n ≤ R) (x : ℕ) (u : Tape K R)
    (i : Fin (K+1)) :
    Near (shove n x u * freq n i.val) (cell (tune n x u i)) (2/(n:ℝ)) := by
  let a : ℝ := pref n x u i * freq n i.val
  have hf := freq_pos hn i.val
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hf.le
  obtain ⟨hm,hm'⟩ := mark_law hn hR ha
  obtain ⟨hj,hj'⟩ := jump_law hn i.val (u i)
  have hr := rest_bound hn u i
  have hr' := mul_nonneg (Nat.cast_nonneg (rest n u i) (α:=ℝ)) hf.le
  have hl := lift_cell ((u i).val + (↑(mark R a):ℤ)) (tune n x u i)
    (by simp only [Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val,tune]; rfl)
  rw [Int.cast_add,Int.cast_natCast,Int.cast_natCast,add_div,← cell] at hl
  suffices Near (shove n x u * freq n i.val) (cell (u i)+(mark R a:ℝ)/R) (2/(n:ℝ)) by
    simpa only [add_zero] using this.trans hl
  refine ⟨0,?_⟩
  rw [Int.cast_zero,sub_zero,split,Nat.cast_add,Nat.cast_add,add_mul,add_mul,abs_le]
  unfold a at hm hm' ⊢
  simp only [div_eq_mul_inv] at hm hm' hj' hr ⊢
  constructor
  · have hn' : 0 ≤ (n:ℝ)⁻¹ := by positivity
    linear_combination hm + hj' + hr' + hn'
  · linear_combination hm' + hj + hr

theorem close (hn : 100 ≤ n) (hR : n ≤ R) (x : ℕ) (u : Tape K R)
    (i : Fin K) :
    Near (phase n (shove n x u) i.val) (cell (wave n x u i.succ)) (11/(n:ℝ)) := by
  have hw : wave n x u i.succ = tune n x u 0 - tune n x u i.succ := by
    simp [wave,flip]
  have h := (tuned hn hR x u 0).sub (tuned hn hR x u i.succ)
  rw [hw]
  apply ((track hn (shove n x u) i.val).trans (h.trans (cell_sub _ _))).weaken
  exact le_of_eq (by ring)

#print axioms tuned
#print axioms close
end
end E68.Ripple
