import CrownPack
namespace E68.Crown
open Finset
noncomputable section
set_option maxHeartbeats 1400000

def req : ℕ → ℕ → ℕ
 | 0, _ => 1
 | r+1, d => 4*d + req r (8*d*d)

variable {ι F : Type} [DecidableEq ι] [Field F] [DecidableEq F]
  {s : Finset ι} {c b : ι → F} {n d r : ℕ}

def zeros (s : Finset ι) (n : ℕ) (c b : ι → F) :=
  (range n).filter (fun k => ∑ i ∈ s, c i * b i ^ k = 0)

def apart (s : Finset ι) (b : ι → F) (h : ℕ) :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ t ≤ h, 0 < t → b i ^ t ≠ b j ^ t

theorem step {i : ι} (hi : i ∈ s) (g : ℕ) :
    twins (zeros s n c b) g ⊆
      zeros (s.erase i) n (fun j => c j * (b j ^ (g+1) - b i ^ (g+1))) b := by
  intro k hk
  obtain ⟨hk₀,hk₁⟩ := mem_filter.mp hk
  obtain ⟨hn,h0⟩ := mem_filter.mp hk₀
  have h1 := (mem_filter.mp hk₁).2
  refine mem_filter.mpr ⟨hn,?_⟩
  have he : ∑ j ∈ s, c j * (b j ^ (g+1) - b i ^ (g+1)) * b j ^ k = 0 := by
    have hv : (∑ j ∈ s, c j * b j ^ (k+g+1))- b i^(g+1)*(∑ j ∈ s,c j*b j^k)=0 := by
      rw [h1,h0];ring
    apply Eq.trans _ hv
    rw [mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [add_assoc,pow_add]
    ring
  rw [←sum_erase_add _ _ hi] at he
  simpa using he

theorem rare (hs : s.card = r+1) (hc : ∀ i ∈ s, c i ≠ 0)
    (hb : ∀ i ∈ s, b i ≠ 0) (hd : 0 < d) (hn : req r d ≤ n)
    (ht : apart s b (req r d)) :
    d * (zeros s n c b).card ≤ n := by
  induction r generalizing s c d with
  | zero =>
    obtain ⟨i,rfl⟩ := card_eq_one.mp hs
    have hh : zeros {i} n c b = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      have hw := (mem_filter.mp hk).2
      rw [sum_singleton] at hw
      exact mul_ne_zero (hc _ (mem_singleton_self _))
        (pow_ne_zero _ (hb _ (mem_singleton_self _))) hw
    simp [hh]
  | succ r ih =>
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
    rw [req] at hn ht
    apply packed hd (by omega) (filter_subset _ _)
    intro g hg
    apply (Nat.mul_le_mul_left _ (card_le_card (step hi g))).trans
    apply ih (by rw [card_erase_of_mem hi,hs];omega) _ _ (by positivity) (by omega)
    · intro j hj k hk hne t htk hpos
      exact ht j (mem_of_mem_erase hj) k (mem_of_mem_erase hk) hne t (by omega) hpos
    · intro j hj
      exact mul_ne_zero (hc j (mem_of_mem_erase hj))
        (sub_ne_zero.mpr (ht j (mem_of_mem_erase hj) i hi (mem_erase.mp hj).1 (g+1)
          (by omega) (by omega)))
    · exact fun j hj => hb j (mem_of_mem_erase hj)

#print axioms step
#print axioms rare
end
end E68.Crown
