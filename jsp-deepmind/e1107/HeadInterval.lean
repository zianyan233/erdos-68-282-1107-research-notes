import SieveBound

/-! 在任意起点的短区间内挑出与 m 互素的整数。 -/
namespace Erdos1107.Shared
open Nat Small Finset

lemma block {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ 5≤p) (N : ℕ) :
    ∃ j : ℕ, N≤j ∧ j<N+24*6^s.card ∧ j ≡ 0 [MOD 8] ∧ ∀ p ∈ s, ¬p ∣ 3*j+1 := by
  have hc : ∀ p ∈ s, (8:ℕ).Coprime p := by
    intro p hp
    obtain ⟨hp,h5⟩ := hs p hp
    exact ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).pow_left 3
  let L := N+24*6^s.card
  have hu := (abs_le.mp (error_bound s N hs 8 0 (by decide) hc)).2
  have hl := (abs_le.mp (error_bound s L hs 8 0 (by decide) hc)).1
  have h1 : (2:ℚ)^s.card * rate s ≥ 1 := rate_lb s (fun p hp => (hs p hp).2)
  have h2 : ((24:ℚ)*6^s.card)/8*rate s > 2*3^s.card := by
    rw [show (6:ℚ)=(3:ℚ)*2 by norm_num,mul_pow]
    have h3 : (0:ℚ)<3^s.card := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left h1 h3.le,h3]
  have hcard : (box s N 8 0).card < (box s L 8 0).card := by
    apply Nat.cast_lt (α:=ℚ) |>.mp
    dsimp only [L] at hl
    push_cast at hl hu
    linarith
  obtain ⟨j,hj,hj'⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨hj,h0,h⟩ := mem_filter.mp hj
  refine ⟨j,?_,mem_range.mp hj,h0,fun p hp => (h p hp).1⟩
  by_contra! hj
  exact hj' (mem_filter.mpr ⟨mem_range.mpr hj,h0,h⟩)

def width (m : ℕ) := 80*6^m.primeFactors.card

lemma interval {m : ℕ} (hm : 0<m) (N : ℕ) :
    ∃ y : ℕ, N≤y ∧ y≤N+width m ∧ 0<y ∧ y.Coprime m := by
  let s := m.primeFactors.filter fun p => 5≤p
  obtain ⟨j,hj,hu,h8,hs⟩ := block (s:=s)
    (fun p hp => ⟨(mem_primeFactors.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩)
    ((N+2)/3)
  have hle := Nat.pow_le_pow_right (by decide : 0<6)
    (card_le_card (show s⊆m.primeFactors from filter_subset _ _))
  have hp : 0<6^s.card := Nat.pow_pos (by decide)
  refine ⟨3*j+1,by omega,by unfold width;omega,by omega,?_⟩
  apply Nat.coprime_of_dvd
  intro p pp hd pd
  by_cases h : 5≤p
  · exact hs p (mem_filter.mpr ⟨mem_primeFactors.mpr ⟨pp,pd,hm.ne'⟩,h⟩) hd
  have h4 : p≠4 := by rintro rfl;exact (by decide : ¬ Nat.Prime 4) pp
  have := pp.two_le
  have hj8 := modEq_zero_iff_dvd.mp h8
  rcases (show p=2 ∨ p=3 by omega) with rfl|rfl <;> omega

#print axioms block
#print axioms interval
end Erdos1107.Shared
