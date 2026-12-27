import CrownOrder
import CrownGrid
namespace E68.Crown
open Finset
noncomputable section
set_option maxHeartbeats 1350000
variable (p : ℕ) [Fact p.Prime] {i g n h d B J : ℕ}

def Z (i k : ℕ) : ZMod p := ∑ j ∈ range (i+1), ((j.factorial:ZMod p)⁻¹)^k
def hits (n k : ℕ) := (range n).filter (fun i => Z p i k = 0)
def matchRow (n J i g : ℕ) := transpose (fun k => twins (hits p n k) g) J i

theorem lower_shift {k : ℕ} (hk : k ∈ matchRow p n J i g) :
    i+g+1 < n ∧ k ∈ zeros (range (g+1)) J (fun _ => (1:ZMod p)) (base p i) := by
  obtain ⟨hk',hv⟩ := mem_filter.mp hk
  obtain ⟨hi,hu⟩ := mem_filter.mp hv
  obtain ⟨hn,ht⟩ := mem_filter.mp hu
  refine ⟨mem_range.mp hn,mem_filter.mpr ⟨hk',?_⟩⟩
  have hw := (mem_filter.mp hi).2
  unfold Z at hw
  rw [Z,show i+g+1+1=(i+1)+(g+1) by omega,sum_range_add,hw,zero_add] at ht
  simpa [base] using ht

theorem shift_count (hp : n ≤ p) (hi : i < n) (ht : i ∉ bad p n h B)
    (hg : g < h) (hd : 0 < d) (hb : req g d ≤ B) (hj : B ≤ J) :
    d*(matchRow p n J i g).card ≤ J := by
  by_cases hn : i+g+1 < n
  · have he : matchRow p n J i g ⊆
        zeros (range (g+1)) J (fun _ => (1:ZMod p)) (base p i) :=
      fun _ hk => (lower_shift p hk).2
    apply (Nat.mul_le_mul_left _ (card_le_card he)).trans
    apply rare (card_range (g+1)) (fun _ _ => one_ne_zero) _ hd (hb.trans hj)
    · intro a ha b hbb hne u hu hu'
      exact usable p hp hi ht hn hg a ha b hbb hne u (hu.trans hb) hu'
    intro a ha
    exact units p (by have := mem_range.mp ha;omega)
  have hh : matchRow p n J i g = ∅ :=
    eq_empty_iff_forall_notMem.mpr (fun _ hk => hn (lower_shift p hk).1)
  simp [hh]

def limit (d : ℕ) := ∑ g ∈ range (4*d), req g (16*d*d)

theorem rectangle (hp : n ≤ p) (hd : 0 < d) (hn : 4*d ≤ n)
    (hb : 16*d*d*pay (4*d) (limit d) ≤ n) (hj : limit d ≤ J) :
    d*(∑ k ∈ range J,(hits p n k).card) ≤ n*J := by
  apply grid hd hn (fun _ => filter_subset _ _)
  intro g hg
  apply sparse_rows (fun _ => (filter_subset _ _).trans (filter_subset _ _))
    (bad p n (4*d) (limit d)) ((Nat.mul_le_mul_left _ (bad_count p hp _ _)).trans hb)
  intro i hi ht
  have hu : req g (16*d*d) ≤ limit d := single_le_sum
    (f:=fun j => req j (16*d*d)) (fun _ _ => Nat.zero_le _) (mem_range.mpr hg)
  exact shift_count p hp hi ht hg (by positivity) hu hj

#print axioms lower_shift
#print axioms shift_count
#print axioms rectangle
end
end E68.Crown
