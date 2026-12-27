import VertInt
namespace E68.Vert
open Finset PowerSeries
noncomputable section
set_option maxHeartbeats 1300000
variable {b : ℕ} {y : ℝ} {U p q : ℤ} {B c : Row}

theorem killed (h : Factor b U c B p q) (i : ℕ) (hi : i ≤ b) :
    (q:ℝ)*V U c B y i = (q*y-p)*re (raise B) i := by
  have he := congrArg (fun x : ℤ => (x:ℝ)) (h i hi)
  simp only [Int.cast_add,Int.cast_mul,Int.cast_zero] at he
  unfold V re
  linarith only [he]

theorem identity (hB : B b = 0) (h : Factor b U c B p q) (f g : Ser) :
    C (q:ℝ) * obj b f g U c B = (C (q:ℝ)*g - C (p:ℝ)*f) * put b (re B) f := by
  have he : C (q:ℝ) * put b (V U c B 0) f = C ((q:ℝ)*0-p) * put b (re (raise B)) f := by
    unfold put
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [←mul_assoc,←map_mul,killed h _ (by have := mem_range.mp hi;omega),map_mul,mul_assoc]
  rw [splitObj hB f g U c 0,mul_add,he,moved hB]
  unfold rem
  simp only [mul_zero,zero_sub,map_neg,map_zero,zero_mul,sub_zero]
  ring

def Live (b : ℕ) (c B : Row) := ∃ i ≤ b, c i ≠ 0 ∨ B i ≠ 0

theorem endpt (hB : B b = 0) (hl : Live b c B) (hv : ht b (V U c B y) < 1) :
    ∃ i < b, B i ≠ 0 ∧ B (i+1) = 0 := by
  have hx : ∃ i ≤ b, B i ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨i,hi,he⟩ := hl
    have hu := lt_of_le_of_lt (ht_le _ hi) hv
    have hz : raise B i = 0 := by
      cases i with
      | zero => rfl
      | succ i => exact h _ (by omega)
    simp only [V,re,J,h i hi,hz,mul_zero,add_zero,Int.cast_zero] at hu
    exact he.elim (fun h => h (force hu)) (fun hn => hn (h _ hi))
  let s := (range (b+1)).filter (fun i => B i ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨i,hi,he⟩ := hx
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩⟩
  let i := s.max' hs
  obtain ⟨hi,he⟩ := mem_filter.mp (s.max'_mem hs)
  have hil : i < b := lt_of_le_of_ne (by have : i ∈ range (b+1) := hi;simpa using this)
    (fun heq => he (show B i = 0 by rw [heq,hB]))
  refine ⟨i,hil,he,?_⟩
  by_contra h
  have ht : i+1 ≤ i := le_max' s (i+1) (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)
  omega

#print axioms identity
#print axioms endpt
end
end E68.Vert
