import VertLift
namespace E68.Vert
open Finset PowerSeries
noncomputable section
set_option maxHeartbeats 1250000
variable {N b : ℕ} {u : ℝ} {f g : Ser} {U : ℤ} {B : Row}

theorem Bbound (hb : b ≤ N) (hf : mass N f ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hg : mass N g ≤ |(U:ℝ)|) (c B : Row) :
    (|(U:ℝ)|-mass N g)*margin N b f u * ht b (re B) ≤
      mass N (obj b f g U c B) + ht b (re c) := by
  have he : C (U:ℝ)*put b (re B) f =
      obj b f g U c B - put b (re c) f - g*put b (re B) f := by unfold obj; ring
  have h := (dif N (obj b f g U c B - put b (re c) f) (g*put b (re B) f)).trans
    (add_le_add (dif _ _ _) (prod _ _ _))
  rw [← he,scale] at h
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left (recover hb (re B) hf hu hu') (sub_nonneg.mpr hg)).trans
  linarith only [h,put_le b (re c) hf]

theorem Vbound (hb : b ≤ N) (hB : B b = 0)
    (hf : mass N f ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1) (g : Ser) (U : ℤ) (c : Row) (y : ℝ) :
    margin N b f u * ht b (V U c B y) ≤
      mass N (obj b f g U c B) + mass N (rem f g y)*ht b (re B) := by
  apply (recover hb _ hf hu hu').trans
  rw [splitObj hB f g U c y]
  have h := dif N (put b (V U c B y) f + rem f g y * put b (re B) f)
    (rem f g y * put b (re B) f)
  rw [add_sub_cancel_right] at h
  exact h.trans (add_le_add le_rfl ((prod _ _ _).trans
    (mul_le_mul_of_nonneg_left (put_le _ _ hf) (nn _ _))))

#print axioms Bbound
#print axioms Vbound
end
end E68.Vert
