import LaneBox
namespace E68.Lane
open Finset PowerSeries E68.Vert
noncomputable section
set_option maxHeartbeats 1500000

theorem nearZ {x : ℝ} (hx : |x| ≤ 1/2) (z : ℤ) : |x| ≤ |z+x| := by
  by_cases h : z=0
  · simp [h]
  have hh : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs h
  have ht := abs_sub_le ((z:ℝ)+x) 0 x
  simp only [add_sub_cancel_right,sub_zero,zero_sub,abs_neg] at ht
  linarith

variable {ι : Type} [Fintype ι] [LinearOrder ι]
    {a : ι → ℤ} {H : ι → ℕ} {K : ℕ → ι → ℝ} {time : ι → ℕ}
def below (H : ι → ℕ) (K : ℕ → ι → ℝ) (i : ι) (n : ℕ) :=
  ∑ j with j < i, H j * |K n j|

structure Lanes (H : ι → ℕ) (K : ℕ → ι → ℝ) (time : ι → ℕ) : Prop where
  cost : ∀ i, 2 * below H K i (time i) ≤ |K (time i) i|
  size : ∀ i, H i * |K (time i) i| + below H K i (time i) ≤ 1/2
  lead : ∀ i, 0 < |K (time i) i|

theorem cut (ha : Small H a) {i : ι} (hh : ∀ j, a j ≠ 0 → j ≤ i) (K : ℕ → ι → ℝ)
    (n : ℕ) :
    |(∑ j, a j * K n j) - a i * K n i| ≤ below H K i n := by
  have he : ∑ j, a j * K n j = ∑ j with j ≤ i, a j * K n j := by
    symm
    apply sum_subset (subset_univ _)
    intro j _ hj
    have hz : a j = 0 := by_contra fun h => hj (mem_filter.mpr ⟨mem_univ _,hh _ h⟩)
    rw [hz,Int.cast_zero,zero_mul]
  have heq : (univ.filter (fun j => j ≤ i)) = insert i (univ.filter (fun j => j < i)) := by
    ext j;simp [le_iff_eq_or_lt]
  rw [he,heq,sum_insert (by simp),add_sub_cancel_left]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha.2 j) (abs_nonneg _)

theorem detect (h : Lanes H K time) (ha : Small H a) (z : ℕ → ℤ) :
    ∃ i, a i ≠ 0 ∧ (∀ j, a j ≠ 0 → j ≤ i) ∧
      |K (time i) i| ≤ 2 * |z (time i) + ∑ j, a j * K (time i) j| := by
  let s := univ.filter (fun i => a i ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ := ha.1
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let i := s.max' hs
  have hn : a i ≠ 0 := (mem_filter.mp (s.max'_mem hs)).2
  have hh (j) (hj : a j ≠ 0) : j ≤ i :=
    le_max' s j (mem_filter.mpr ⟨mem_univ _,hj⟩)
  refine ⟨i,hn,hh,?_⟩
  let x := ∑ j, a j * K (time i) j
  let t := (a i:ℝ)*K (time i) i
  have ht : |K (time i) i| ≤ |t| := by
    rw [show t = (a i:ℝ)*K (time i) i from rfl,abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Int.one_le_abs hn)
  have hu : |t| ≤ (H i:ℝ) * |K (time i) i| := by
    unfold t;rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha.2 i) (abs_nonneg _)
  have hw : |x-t| ≤ below H K i (time i) := cut ha hh K _
  have hx : |x| ≤ 1/2 := by
    have htt := abs_sub_le x t 0
    simp only [sub_zero] at htt
    linarith only [htt,hw,hu,h.size i]
  have hy : |t| ≤ |x-t| + |x| := by
    simpa only [sub_zero,abs_sub_comm t x] using abs_sub_le t x 0
  exact (show |K (time i) i| ≤ 2 * |x| by linarith only [ht,hy,hw,h.cost i]).trans
    (mul_le_mul_of_nonneg_left (nearZ hx _) (by norm_num))

#print axioms cut
#print axioms detect
end
end E68.Lane
