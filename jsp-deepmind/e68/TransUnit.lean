import TransShift
import TransSieve

namespace E68.Transfer.Sharp
open Finset
set_option maxHeartbeats 1350000

def A (n h k : ℕ) := k*u n h h + u n h (h+1)
def B (n h k : ℕ) := k*v n h h + v n h (h+1)

theorem unit_det (n h m : ℕ) :
    (P (n+h) h:ℤ)*(m*(u n h (h+1):ℤ)+v n h (h+1)) -
    (P (n+h) (h+1):ℤ)*(m*(u n h h:ℤ)+v n h h) = (-1:ℤ)^h := by
  apply mul_left_cancel₀ (show (h.factorial:ℤ) ≠ 0 by positivity)
  have hv {l : ℕ} (hl : h ≤ l) :
      (h.factorial:ℤ)*v n h l = Z n h*(P (n+h) l:ℤ)+Q (n+h) l := by exact_mod_cast vfac hl n
  have hu (l : ℕ) :
      (h.factorial:ℤ)*u n h l = U n h*(P (n+h) l:ℤ) := by exact_mod_cast ufac n h l
  linear_combination (P (n+h) h:ℤ)*(hv (Nat.le_succ h)) - (P (n+h) (h+1):ℤ)*(hv le_rfl)
    + (P (n+h) h:ℤ)*m*(hu (h+1)) - (P (n+h) (h+1):ℤ)*m*(hu h) + det (n+h) h

theorem norm_det (n h : ℕ) :
    (u n h h:ℤ)*v n h (h+1) - (u n h (h+1):ℤ)*v n h h = (-1:ℤ)^h * (n+h).choose n := by
  have ht := unit_det n h 0
  simp only [Nat.cast_zero,zero_mul,zero_add] at ht
  unfold u;push_cast
  linear_combination ((n+h).choose n:ℤ)*ht

def bad (n h p m : ℕ) :=
  (range (4*n)).filter (fun i => p ∣ m*A n h (i+1)+B n h (i+1))

theorem residue {n h p j k m : ℕ} (hp : p.Prime)
    (hj : j ∈ bad n h p m) (hk : k ∈ bad n h p m) :
    j ≡ k [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  let s := (m:ZMod p)*u n h h + v n h h
  let t := (m:ZMod p)*u n h (h+1) + v n h (h+1)
  have eq {l : ℕ} (hl : l ∈ bad n h p m) : ((l:ZMod p)+1)*s+t = 0 := by
    have hh' := (ZMod.natCast_eq_zero_iff _ _).mpr (mem_filter.mp hl).2
    rw [A,B] at hh'
    dsimp only [s,t]
    push_cast at hh'
    linear_combination hh'
  have hd : (P (n+h) h:ZMod p)*t - P (n+h) (h+1)*s ≠ 0 := by
    have ht := congrArg (fun z : ℤ => (z:ZMod p)) (unit_det n h m)
    push_cast at ht
    dsimp only [s,t];rw [ht]
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hu : s ≠ 0 := by
    intro he
    have hv := eq hj
    rw [he,mul_zero,zero_add] at hv
    exact hd (by rw [he,hv,mul_zero,mul_zero,sub_zero])
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  apply mul_right_cancel₀ hu
  linear_combination eq hj - eq hk

theorem bad_count {n h p L : ℕ} (m : ℕ) (hp : p.Prime) (hu : 4*n ≤ L*p) :
    (bad n h p m).card ≤ L := by
  conv => rhs; rw [← card_range L]
  apply card_le_card_of_injOn (fun j => j/p)
  · intro j hj
    refine mem_range.mpr ((Nat.div_lt_iff_lt_mul hp.pos).mpr ?_)
    exact (mem_range.mp (mem_filter.mp hj).1).trans_le hu
  · intro i hi j hj he
    have hm : i%p = j%p := residue hp hi hj
    have hx := Nat.mod_add_div i p
    rw [hm,show i/p=j/p from he,Nat.mod_add_div] at hx
    exact hx.symm

def holes (n h p : ℕ) := bad n h p 0 ∪ bad n h p 1

theorem holes_le {n h p L : ℕ} (hp : p.Prime) (hu : 4*n ≤ L*p) :
    (holes n h p).card ≤ L+L :=
  (card_union_le _ _).trans (Nat.add_le_add (bad_count _ hp hu) (bad_count _ hp hu))

theorem avoid {n h : ℕ} (hn : 4^24 ≤ n) :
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
      exact holes_le (L:=4) (Nat.mem_primeFactors.mp hpf).1 (by omega)
    have := num_small hn;omega
  have hv : V.card ≤ 2*n := by
    have hx : V.card ≤ (bigP n).card * 2 := by
      apply card_biUnion_le_card_mul
      intro p hp
      obtain ⟨hp,h4⟩ := mem_filter.mp hp
      exact holes_le (L:=1) (Nat.mem_primeFactors.mp hp).1 (by omega)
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

#print axioms unit_det
#print axioms norm_det
#print axioms avoid
end E68.Transfer.Sharp
