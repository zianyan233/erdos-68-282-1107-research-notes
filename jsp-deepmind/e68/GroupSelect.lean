import GroupCount
namespace E68.Grouped
open Finset
noncomputable section
set_option maxHeartbeats 1450000

def fee (I : Finset ℕ) (d : ℕ → ℕ) (M : ℕ) (j : Idx) : ℝ :=
  M * vol sizeH (node d) (nodes d I) * vol sizeH (node d) ((nodes d I).erase j)

variable {M : ℕ} {a : ℕ → ℤ} {d b : ℕ → ℕ} {I J v : Finset ℕ} {j : Idx}

theorem fee_pos (hm : 0 < M) (hI : ∀ i ∈ I, 2 ≤ i) (d : ℕ → ℕ) (j : Idx) :
    0 < fee I d M j := by
  have h := nodes_clean d hI
  exact mul_pos (mul_pos (by positivity) h.prodpos) (h.mono (erase_subset _ _)).prodpos

theorem choose_row (hm : 0 < M) (hv : M ∈ v) (ht : ∀ m ∈ v, m ≤ M)
    (hv0 : ∀ m ∈ v, 0 < m) (ha : ∀ m ∈ v, a m ≠ 0) (h1 : I ⊆ J)
    (hi : ∀ i ∈ I, 2 ≤ i) (hd : ∀ i ∈ J, 0 < d i)
    (hs : ∀ i ∈ I, ∀ k ∈ J, k ∉ I → level d i < level d k)
    (hj : j ∈ nodes d I) (hb : b M < ∑ i ∈ I, d i) :
    ∃ l : ℕ, 0 < l ∧ l ≤ ∑ i ∈ I, d i ∧ ∃ x : ℝ,
      fee I d M j ≤ x ∧ rowCount J v d b a l x ≠ 0 := by
  have hsize : ∀ m ∈ v, sizeH.w (coin a m) = m := by
    intro m h
    exact size_coin (hv0 m h) (Int.cast_ne_zero.mpr (ha _ h))
  rw [← nodes_card] at hb
  have cut := makeCut hm hv hb ht hsize
  obtain ⟨k,hk,he⟩ := bound (nodes_clean d hi) hj (nodes_sub d h1) (nodes_tail d hs)
    (fun _ h => unit_size h) (by positivity) cut
  rw [nodes_card] at hk
  exact ⟨k+1,by omega,hk,count_of_bound b a hd hv0 (fee_pos hm hi d j) he⟩

#print axioms choose_row
end
end E68.Grouped
