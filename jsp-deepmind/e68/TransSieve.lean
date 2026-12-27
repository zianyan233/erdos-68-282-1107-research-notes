import Mathlib.Algebra.Field.ZMod
import TransPrimes

namespace E68.Transfer
open Finset
set_option maxHeartbeats 1180000

def bad (n h p m : ℕ) :=
  (range (4*n)).filter (fun i => p ∣ m*A n h (i+1)+B n h (i+1))

theorem residue {n h p j k m : ℕ} (hp : p.Prime) (hh : h < p)
    (hj : j ∈ bad n h p m) (hk : k ∈ bad n h p m) :
    j ≡ k [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  let u := (m:ZMod p)*P n h + Q n h
  let v := (m:ZMod p)*P n (h+1) + Q n (h+1)
  have eq {l : ℕ} (hl : l ∈ bad n h p m) : ((l:ZMod p)+1)*u+v = 0 := by
    have hh' := (ZMod.natCast_eq_zero_iff _ _).mpr (mem_filter.mp hl).2
    rw [A,B] at hh'
    dsimp only [u,v]
    push_cast at hh'
    linear_combination hh'
  have hd : (P n h:ZMod p)*v - P n (h+1)*u ≠ 0 := by
    have hn : (h.factorial:ZMod p) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff,hp.dvd_factorial];omega
    have ht := congrArg (fun z : ℤ => (z:ZMod p)) (det n h)
    push_cast at ht
    have hy : (P n h:ZMod p)*v - P n (h+1)*u = (-1:ZMod p)^h * h.factorial := by
      dsimp only [u,v]
      linear_combination ht
    rw [hy]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hn
  have hu : u ≠ 0 := by
    intro he
    have hv := eq hj
    rw [he,mul_zero,zero_add] at hv
    exact hd (by rw [he,hv,mul_zero,mul_zero,sub_zero])
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  apply mul_right_cancel₀ hu
  linear_combination eq hj - eq hk

theorem bad_count {n h p L : ℕ} (m : ℕ) (hp : p.Prime) (hh : h < p) (hu : 4*n ≤ L*p) :
    (bad n h p m).card ≤ L := by
  conv => rhs; rw [← card_range L]
  apply card_le_card_of_injOn (fun j => j/p)
  · intro j hj
    refine mem_range.mpr ((Nat.div_lt_iff_lt_mul hp.pos).mpr ?_)
    exact (mem_range.mp (mem_filter.mp hj).1).trans_le hu
  · intro i hi j hj he
    have hm : i%p = j%p := residue hp hh hi hj
    have hx := Nat.mod_add_div i p
    rw [hm,show i/p=j/p from he,Nat.mod_add_div] at hx
    exact hx.symm

def holes (n h p : ℕ) := bad n h p 0 ∪ bad n h p 1

theorem holes_le {n h p L : ℕ} (hp : p.Prime) (hh : h < p) (hu : 4*n ≤ L*p) :
    (holes n h p).card ≤ L+L :=
  (card_union_le _ _).trans (Nat.add_le_add (bad_count _ hp hh hu) (bad_count _ hp hh hu))

theorem avoid {n h : ℕ} (hn : 4^24 ≤ n) (hh : h ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4*n ∧ (B n h k).Coprime (d n) ∧
      (A n h k+B n h k).Coprime (d n) := by
  let U := (smallP n).biUnion (holes n h)
  let V := (bigP n).biUnion (holes n h)
  have hu : U.card ≤ n := by
    have hx : U.card ≤ (smallP n).card * 8 := by
      apply card_biUnion_le_card_mul
      intro p hp
      have hpf := (mem_filter.mp hp).1
      have hl := bigger hpf
      exact holes_le (L:=4) (Nat.mem_primeFactors.mp hpf).1 (by omega) (by omega)
    have := num_small hn;omega
  have hv : V.card ≤ 2*n := by
    have hx : V.card ≤ (bigP n).card * 2 := by
      apply card_biUnion_le_card_mul
      intro p hp
      obtain ⟨hp,h4⟩ := mem_filter.mp hp
      exact holes_le (L:=1) (Nat.mem_primeFactors.mp hp).1 (by omega) (by omega)
    have := num_big (by omega : 2 ≤ n);omega
  have he : ¬ range (4*n) ⊆ U ∪ V := by
    intro he
    have ht := (card_le_card he).trans (card_union_le _ _)
    rw [card_range] at ht;omega
  obtain ⟨j,hj,hout⟩ := not_subset.mp he
  have hs (p : ℕ) (hp : p.Prime) (hd : p ∣ d n) : j ∉ holes n h p := by
    have hpf := hp.mem_primeFactors hd (dpos (by omega : 2 ≤ n)).ne'
    intro ha
    apply hout
    apply mem_union.mpr
    by_cases h4 : p ≤ 4*n
    · exact Or.inl (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hpf,h4⟩,ha⟩)
    · exact Or.inr (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hpf,by omega⟩,ha⟩)
  refine ⟨j+1,by omega,mem_range.mp hj,?_,?_⟩
  · apply Nat.coprime_of_dvd
    intro p hp hb hd
    exact hs p hp hd (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hj,by simpa using hb⟩)))
  · apply Nat.coprime_of_dvd
    intro p hp hb hd
    exact hs p hp hd (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hj,by simpa using hb⟩)))

#print axioms bad_count
#print axioms avoid
end E68.Transfer
