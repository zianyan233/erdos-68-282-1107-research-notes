import LaneOriginal
namespace E68.Lane
open Finset PowerSeries E68.Vert Filter Topology
noncomputable section
set_option maxHeartbeats 1100000
variable {G : Ser} {E : ℝ}

theorem root_pick (hg : value G 0) (he : ∀ N, mass N G ≤ E) (k : ℕ) :
    |coeff k G| ≤ E / 2 := by
  unfold value at hg
  have hh := ((hg.tendsto_sum_nat.sub_const (coeff k G)).abs).add_const |coeff k G|
  have hs : |0 - coeff k G| + |coeff k G| ≤ E := by
    apply le_of_tendsto hh
    filter_upwards [eventually_gt_atTop k] with n hn
    change |(∑ i ∈ range n,coeff i G)-coeff k G| + |coeff k G| ≤ E
    have hk : k ∈ range n := mem_range.mpr hn
    rw [←sum_erase_add _ _ hk,add_sub_cancel_right]
    apply (add_le_add (abs_sum_le_sum_abs _ _) le_rfl).trans
    rw [sum_erase_add _ _ hk]
    exact (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ n))
      (fun _ _ _ => abs_nonneg _)).trans (he n)
  rw [zero_sub,abs_neg] at hs
  linarith

#print axioms root_pick
end
end E68.Lane
