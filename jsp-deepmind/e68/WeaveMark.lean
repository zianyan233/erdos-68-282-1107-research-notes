import CrownZeros
namespace E68.Crown
open Finset
noncomputable section
set_option maxHeartbeats 1450000
variable {ι F : Type} [DecidableEq ι] [Field F] [DecidableEq F]
  {s : Finset ι} {c b : ι → F} {n d r : ℕ} {a : ι}

def marker (s : Finset ι) (b : ι → F) (h : ℕ) (a : ι) :=
  ∀ j ∈ s, a ≠ j → ∀ t ≤ h, 0 < t → b a ^ t ≠ b j ^ t

theorem marked (hs : s.card = r+1) (ha : a ∈ s) (hc : c a ≠ 0)
    (hb : b a ≠ 0) (hd : 0 < d) (hn : req r d ≤ n)
    (ht : marker s b (req r d) a) :
    d * (zeros s n c b).card ≤ n := by
  induction r generalizing s c d with
  | zero =>
    obtain ⟨i,rfl⟩ := card_eq_one.mp hs
    obtain rfl := mem_singleton.mp ha
    have hh : zeros {a} n c b = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      have hw := (mem_filter.mp hk).2
      rw [sum_singleton] at hw
      exact mul_ne_zero hc (pow_ne_zero _ hb) hw
    simp [hh]
  | succ r ih =>
    have h0 : 0 < (s.erase a).card := by rw [card_erase_of_mem ha,hs];omega
    obtain ⟨i,hi⟩ := card_pos.mp h0
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    rw [req] at hn ht
    apply packed hd (by omega) (filter_subset _ _)
    intro g hg
    apply (Nat.mul_le_mul_left _ (card_le_card (step hi g))).trans
    apply ih (by rw [card_erase_of_mem hi,hs];omega) (mem_erase.mpr ⟨hne.symm,ha⟩) _
      (by positivity) (by omega)
    · intro j hj hne' t htk hpos
      exact ht j (mem_of_mem_erase hj) hne' t (by omega) hpos
    · exact mul_ne_zero hc (sub_ne_zero.mpr
        (ht i hi hne.symm (g+1) (by omega) (by omega)))

#print axioms marked
end
end E68.Crown
