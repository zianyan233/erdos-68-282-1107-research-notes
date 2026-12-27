import WronskiOrders

/-! BR §2：特征零，任意 k。k 个线性无关多项式之和为常数，
且 r ≥ k(k-1)，则不可能至多有一个低根（按所有列取并）。 -/
namespace Erdos1107.Wronski
noncomputable section
open Polynomial Matrix Finset
variable {K : Type*} [Field K] {k r : ℕ}

lemma point_cost {j u m r : ℕ} (h : m=0 ∨ r≤m) (hu : u≤r) (he : m-u≤j) :
    r*m ≤ r*j+u*m := by
  rcases h with he'|he'
  · simp [he']
  have ht := Nat.mul_le_mul_left r (show m≤j+u by omega)
  have hl := Nat.mul_le_mul_left u he'
  nlinarith

def mass (f : Fin k → K[X]) (t : K) := ∑ i,(f i).rootMultiplicity t

theorem local_cost (f : Fin k → K[X]) (hn : (jet f).det ≠ 0)
    (hk : k-1≤r) (t : K)
    (hh : ∀ i, (f i).rootMultiplicity t=0 ∨ r≤(f i).rootMultiplicity t) :
    r*mass f t ≤ r*(jet f).det.rootMultiplicity t + (k-1)*mass f t := by
  apply le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_left r (det_high f hn t)) _)
  unfold mass
  rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun i _ => point_cost (hh i) hk le_rfl

theorem exception_cost (f : Fin k → K[X]) (hn : (jet f).det ≠ 0)
    (hk : 2≤k) (hr : 0<r) (t : K) :
    r*mass f t < r*(jet f).det.rootMultiplicity t + (k-1)*mass f t + r*debit k := by
  by_cases h : mass f t=0
  · rw [h,mul_zero]
    exact lt_of_lt_of_le (Nat.mul_pos hr (debit_pos hk)) (Nat.le_add_left _ _)
  have he : mass f t ≤ _ := det_exception f hn t
  have := Nat.mul_le_mul_left r he
  have := Nat.mul_pos (show 0 < k-1 by omega) (Nat.pos_of_ne_zero h)
  nlinarith

theorem roots_total [DecidableEq K] (p : K[X]) (S : Finset K) (h : p.roots.toFinset ⊆ S) :
    ∑ t ∈ S, p.rootMultiplicity t = p.roots.card := by
  simp_rw [← count_roots]
  rw [← sum_subset h,Multiset.toFinset_sum_count_eq]
  intro t _ ht
  exact Multiset.count_eq_zero.mpr (fun hm => ht (Multiset.mem_toFinset.mpr hm))

theorem global_cost (f : Fin k → K[X]) (hn : (jet f).det ≠ 0)
    (hs : ∀ i,(f i).Splits) (hk : 2≤k) (hr : k-1≤r) (a : K)
    (h : ∀ t : K, t≠a → ∀ i, (f i).rootMultiplicity t=0 ∨ r≤(f i).rootMultiplicity t) :
    r * (∑ i,(f i).natDegree) <
       r * (jet f).det.natDegree + (k-1) * (∑ i,(f i).natDegree) + r*debit k := by
  classical
  let S := insert a ((jet f).det.roots.toFinset ∪ univ.biUnion (fun i => (f i).roots.toFinset))
  have ha : a∈S := mem_insert_self _ _
  have hsum : ∑ t ∈ S, mass f t = ∑ i,(f i).natDegree := by
    unfold mass
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [(hs i).natDegree_eq_card_roots]
    apply roots_total
    intro t ht
    exact mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,ht⟩))
  have hdet : ∑ t ∈ S, (jet f).det.rootMultiplicity t ≤ (jet f).det.natDegree := by
    rw [roots_total _ _ (fun t ht => mem_insert_of_mem (mem_union_left _ ht))]
    exact card_roots' _
  have hx : r * ∑ t∈S.erase a,mass f t ≤
      r * (∑ t∈S.erase a,(jet f).det.rootMultiplicity t) + (k-1)*(∑ t∈S.erase a,mass f t) := by
    rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib]
    exact sum_le_sum fun t ht => local_cost f hn hr t (h t (mem_erase.mp ht).1)
  rw [←hsum,←sum_erase_add _ _ ha]
  rw [←sum_erase_add _ _ ha] at hdet
  have h₁ := exception_cost f hn hk (show 0<r by omega) a
  have h₂ := Nat.mul_le_mul_left r hdet
  simp only [Nat.mul_add] at h₂ ⊢
  omega

theorem no_low_single [CharZero K] (f : Fin k → K[X]) (hi : LinearIndependent K f)
    (hs : ∀ i,(f i).Splits) (hk : 2≤k) (hr : k*(k-1)≤r)
    (hc : (∑ i,f i).natDegree=0) (a : K)
    (h : ∀ t : K, t≠a → ∀ i, (f i).rootMultiplicity t=0 ∨ r≤(f i).rootMultiplicity t) :
    False := by
  have ht : k-1≤r :=
    le_trans (by simpa using Nat.mul_le_mul_right (k-1) (show 1≤k by omega)) hr
  have hn := det_ne hi
  have hb := global_cost f hn hs hk ht a h
  have ht' : (k-1)*(∑ i,(f i).natDegree) + r*((jet f).det.natDegree+debit k) ≤
      r*(∑ i,(f i).natDegree) := by
    have h₁ := sum_le_sum (s:=univ) fun i _ => top_degree f hn hc i
    rw [sum_add_distrib,sum_const,sum_const,card_univ,Fintype.card_fin,
        smul_eq_mul,smul_eq_mul] at h₁
    have h₂ := Nat.mul_le_mul_left (k-1) h₁
    have h₃ := Nat.mul_le_mul_right (∑ i,(f i).natDegree - ((jet f).det.natDegree+debit k)) hr
    rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib] at h₃
    have hd := top_degree f hn hc ⟨0,by omega⟩
    have hh : (jet f).det.natDegree+debit k ≤ ∑ i,(f i).natDegree := by omega
    have h₄ := Nat.mul_le_mul_left (k*(k-1)) hh
    have h₅ := Nat.mul_le_mul_left r hh
    nlinarith
  rw [Nat.mul_add] at ht'
  omega

theorem two_low [CharZero K] [IsAlgClosed K] (f : Fin k → K[X]) (hi : LinearIndependent K f)
    (hk : 2≤k) (hr : k*(k-1)≤r) (hc : (∑ i,f i).natDegree=0) (a : K) :
    ∃ t : K, t≠a ∧ ∃ i, 0<(f i).rootMultiplicity t ∧ (f i).rootMultiplicity t<r := by
  by_contra! hn
  apply no_low_single f hi (fun _ => IsAlgClosed.splits _) hk hr hc a
  intro t ht i
  exact or_iff_not_imp_left.mpr fun h0 => hn t ht i (Nat.pos_of_ne_zero h0)

#print axioms point_cost
#print axioms local_cost
#print axioms exception_cost
#print axioms roots_total
#print axioms global_cost
#print axioms no_low_single
#print axioms two_low
end
end Erdos1107.Wronski
