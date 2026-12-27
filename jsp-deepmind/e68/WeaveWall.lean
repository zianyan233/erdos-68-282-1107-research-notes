import WeaveMark
namespace E68.Crown
open Finset Polynomial
noncomputable section
set_option maxHeartbeats 1400000
variable {ι : Type} [Fintype ι]
  {p : ℕ} [Fact p.Prime] {a : ι} {m n B : ℕ}

def barrier (P : ι → Polynomial (ZMod p)) (a : ι) (B : ℕ) : Finset (ZMod p) :=
  univ.biUnion fun j => (range B).biUnion fun t =>
    (P a ^ (t+1) - P j ^ (t+1)).roots.toFinset

def wall (P : ι → Polynomial (ZMod p)) (a : ι) (n B : ℕ) :=
  (range n).filter fun i : ℕ => (i:ZMod p) ∈ barrier P a B

theorem cost (P : ι → Polynomial (ZMod p)) (hP : ∀ j, (P j).natDegree ≤ m)
    (hp : n ≤ p) (a : ι) (B : ℕ) :
    (wall P a n B).card ≤ Fintype.card ι * (B*(B*m)) := by
  have hj (j : ι) : ((range B).biUnion fun t =>
      (P a ^ (t+1) - P j ^ (t+1)).roots.toFinset).card ≤ B*(B*m) := by
    apply (card_biUnion_le_card_mul _ _ (B*m) _).trans (by simp)
    intro t ht
    apply ((Multiset.toFinset_card_le _).trans (card_roots' _)).trans
    apply (natDegree_sub_le _ _).trans
    rw [natDegree_pow,natDegree_pow]
    apply max_le
    all_goals nlinarith only [Nat.mul_le_mul (show t+1 ≤ B from mem_range.mp ht) (hP a),
      Nat.mul_le_mul (show t+1 ≤ B from mem_range.mp ht) (hP j)]
  have hu : (barrier P a B).card ≤ Fintype.card ι * (B*(B*m)) :=
    card_biUnion_le_card_mul _ _ _ (fun j _ => hj j)
  apply le_trans _ hu
  apply card_le_card_of_injOn (fun i : ℕ => (i:ZMod p))
  · exact fun _ hi => (mem_filter.mp hi).2
  intro i hi j hj he
  have hi' := lt_of_lt_of_le (mem_range.mp (mem_filter.mp hi).1) hp
  have hj' := lt_of_lt_of_le (mem_range.mp (mem_filter.mp hj).1) hp
  have hw : i%p = j%p := (ZMod.natCast_eq_natCast_iff i j p).mp he
  simpa [Nat.mod_eq_of_lt hi',Nat.mod_eq_of_lt hj'] using hw

theorem free {P : ι → Polynomial (ZMod p)} {i : ℕ} (hi : i < n)
    (hc : i ∉ wall P a n B)
    (hP : ∀ j, a ≠ j → (P a).natDegree ≠ (P j).natDegree) :
    marker univ (fun j => ((P j).eval (↑i))⁻¹) B a := by
  intro j _ hne t ht ht0 he
  have hn : P a ^ t - P j ^ t ≠ 0 := by
    rw [Ne,sub_eq_zero]
    intro hy
    have hh := congrArg natDegree hy
    rw [natDegree_pow,natDegree_pow] at hh
    exact hP _ hne (Nat.eq_of_mul_eq_mul_left ht0 hh)
  apply hc
  refine mem_filter.mpr ⟨mem_range.mpr hi,mem_biUnion.mpr ⟨j,mem_univ _,
    mem_biUnion.mpr ⟨t-1,mem_range.mpr (by omega),?_⟩⟩⟩
  simp only [inv_pow,inv_inj] at he
  rw [show t-1+1=t by omega,Multiset.mem_toFinset,mem_roots hn,IsRoot,
    eval_sub,eval_pow,eval_pow,he,sub_self]

#print axioms cost
#print axioms free
end
end E68.Crown
