import GroupNorm
import FiberRoot
namespace E68.Grouped
open HahnSeries
noncomputable section
set_option maxHeartbeats 1250000
abbrev Series := HahnSeries ℝ ℂ

open scoped Classical in
def topMass (f : Series) : ℝ := if f=0 then 0 else Real.exp (-f.order)

theorem tm {f : Series} (hf : f ≠ 0) : topMass f = Real.exp (-f.order) := by
  simp [topMass,hf]

theorem tm0 : topMass 0 = 0 := by simp [topMass]

theorem tmpos (f : Series) : 0 ≤ topMass f := by
  unfold topMass
  split
  · exact le_rfl
  exact (Real.exp_pos _).le

theorem tmul (f g : Series) : topMass (f*g)=topMass f*topMass g := by
  by_cases hf : f=0
  · simp [hf,tm0]
  by_cases hg : g=0
  · simp [hg,tm0]
  rw [tm (mul_ne_zero hf hg),tm hf,tm hg,order_mul hf hg,neg_add,Real.exp_add]

theorem tadd (f g : Series) : topMass (f+g) ≤ max (topMass f) (topMass g) := by
  by_cases hf : f=0
  · simp [hf]
  by_cases hg : g=0
  · simp [hg]
  by_cases h : f+g=0
  · rw [h,tm0];exact (tmpos _).trans (le_max_left _ _)
  rw [tm h,tm hf,tm hg]
  rcases min_le_iff.mp (min_order_le_order_add h) with h1|h1
  · exact (Real.exp_le_exp.mpr (neg_le_neg h1)).trans (le_max_left _ _)
  exact (Real.exp_le_exp.mpr (neg_le_neg h1)).trans (le_max_right _ _)

def sizeH : Size Series where
  w := topMass
  zero := tm0
  nonneg := tmpos
  one := by simp [tm (one_ne_zero : (1:Series)≠0),order_one]
  neg := by
    intro x
    by_cases h : x=0
    · simp [h]
    rw [tm (neg_ne_zero.mpr h),tm h,order_neg]
  mul := tmul
  add := tadd

theorem size_atom (x : ℝ) {a : ℂ} (ha : a ≠ 0) :
    sizeH.w (single x a) = Real.exp (-x) := by
  change topMass _ = _
  rw [tm (single_ne_zero ha),order_single ha]

theorem size_coin {m : ℕ} (hm : 0 < m) {a : ℂ} (ha : a ≠ 0) :
    sizeH.w (single (-Real.log m) a) = m := by
  rw [size_atom _ ha,neg_neg,Real.exp_log (by positivity)]

theorem distance {x y : ℝ} {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : x=y → a ≠ b) :
    sizeH.w (single x a-single y b) =
    max (sizeH.w (single x a)) (sizeH.w (single y b)) := by
  rcases lt_trichotomy x y with h|rfl|h
  · rw [sub_eq_add_neg, sizeH.lead, max_eq_left]
    · rw [size_atom _ ha,size_atom _ hb]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [sizeH.neg,size_atom _ ha,size_atom _ hb]
    exact Real.exp_lt_exp.mpr (by linarith)
  · rw [← single_sub,size_atom _ (sub_ne_zero.mpr (hd rfl)),size_atom _ ha,
      size_atom _ hb,max_self]
  rw [sub_eq_add_neg,add_comm, sizeH.lead, sizeH.neg,max_eq_right]
  · rw [size_atom _ ha,size_atom _ hb]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [sizeH.neg,size_atom _ ha,size_atom _ hb]
  exact Real.exp_lt_exp.mpr (by linarith)

#print axioms tmul
#print axioms distance
end
end E68.Grouped
