import LaneOriginal
namespace E68.Lane
open Finset E68.Vert Polynomial
noncomputable section
set_option maxHeartbeats 1200000
variable {ι : Type} [Fintype ι] {b N m x D : ℕ} {A : Deck ι} {a : ι → ℤ} {z : Row}

theorem top_front (hz : ∀ n > b, z n = 0) (n : ℕ) : (front b z).coeff n = z n := by
  rw [front,finsetSum_coeff]
  simp only [coeff_monomial,Finsupp.single_apply]
  by_cases hn : n ≤ b
  · simp [hn]
  · simp [hn,hz n (lt_of_not_ge hn)]

theorem top_proj (hz : ∀ n > b, z n = 0)
    (hk : ∀ i, a i ≠ 0 → A.k i + 1 < N) {n : ℕ} (hn : N ≤ n) :
    (projected b m x D A z a).coeff n = z n := by
  rw [projected,coeff_add,top_front hz,finsetSum_coeff]
  suffices (∑ i, (oneLane m x D (A.j i) (A.k i) (a i)).coeff n) = 0 by rw [this,add_zero]
  apply sum_eq_zero
  intro i _
  by_cases hi : a i = 0
  · simp [oneLane,hi]
  have h : A.k i+1 < n := lt_of_lt_of_le (hk i hi) hn
  have h' : A.k i < n := by omega
  simp [oneLane,coeff_monomial,Ne.symm h.ne,Ne.symm h'.ne]

theorem top_deg (hz : ∀ n > b, z n = 0) (hk : ∀ i, a i ≠ 0 → A.k i + 1 < N)
    (ht : ∀ n > N, z n = 0) (hn : z N ≠ 0) :
    (projected b m x D A z a).natDegree = N := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n h
    exact (top_proj hz hk h.le).trans (ht n h)
  · rwa [top_proj hz hk le_rfl]

#print axioms top_proj
#print axioms top_deg
end
end E68.Lane
