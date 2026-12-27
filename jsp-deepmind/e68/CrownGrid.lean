import CrownPack
namespace E68.Crown
open Finset
set_option maxHeartbeats 1250000
variable {s : ℕ → Finset ℕ} {d n J : ℕ}

theorem grid (hd : 0 < d) (hn : 4*d ≤ n) (hs : ∀ k, s k ⊆ range n)
    (he : ∀ g < 4*d, 8*d*d*(∑ k ∈ range J,(twins (s k) g).card) ≤ n*J) :
    d * (∑ k ∈ range J, (s k).card) ≤ n*J := by
  let T (k g : ℕ) := (twins (s k) g).card
  have hp : (4*d)*(∑ k ∈ range J, (s k).card) ≤ J*(n+4*d) +
      (4*d)*∑ g ∈ range (4*d), ∑ k ∈ range J,T k g := by
    have hr : J*(n+4*d) = ∑ _ ∈ range J,(n+4*d) := by simp
    rw [sum_comm (s:=range (4*d)) (t:=range J),mul_sum,mul_sum,hr,←sum_add_distrib]
    exact sum_le_sum fun k _ => pack (hs k) _
  have hh : 8*d*d * (∑ g ∈ range (4*d),∑ k ∈ range J,T k g) ≤ (4*d)*(n*J) := by
    rw [mul_sum]
    simpa [T] using sum_le_sum (s:=range (4*d)) (fun g hg => he g (mem_range.mp hg))
  have hm : 4*d * (∑ g ∈ range (4*d),∑ k ∈ range J,T k g) ≤ 2*(n*J) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*d by omega)
    nlinarith only [hh]
  nlinarith only [hp,hm,Nat.mul_le_mul_right J hn]

def transpose (s : ℕ → Finset ℕ) (J i : ℕ) :=
  (range J).filter (fun k => i ∈ s k)

theorem on_rows (hs : ∀ k, s k ⊆ range n) (J : ℕ) :
    ∑ k ∈ range J, (s k).card = ∑ i ∈ range n,(transpose s J i).card := by
  have hp (k : ℕ) : (s k).card =
      ∑ i ∈ range n, if i ∈ s k then 1 else 0 := by
    rw [←sum_filter]
    have hid : (range n).filter (fun i => i ∈ s k) = s k := by
      ext i;simp only [mem_filter,and_iff_right_iff_imp];exact fun h => hs _ h
    simp [hid]
  simp_rw [hp]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [←sum_filter]
  simp [transpose]

theorem sparse_rows (hs : ∀ k, s k ⊆ range n) (bad : Finset ℕ)
    (hb : (16*d*d)*bad.card ≤ n)
    (ht : ∀ i < n, i ∉ bad → 16*d*d*(transpose s J i).card ≤ J) :
    8*d*d*(∑ k ∈ range J,(s k).card) ≤ n*J := by
  rw [on_rows hs]
  have he : 16*d*d*(∑ i ∈ range n,(transpose s J i).card) ≤ n*J + bad.card*(16*d*d*J) := by
    let W (i : ℕ) := if i ∈ bad then 16*d*d*J else 0
    have hw : ∑ i ∈ range n,W i ≤ bad.card*(16*d*d*J) := by
      unfold W
      rw [←sum_filter,sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_le_card (fun i hi => (mem_filter.mp hi).2))
    have hr : ∑ i ∈ range n,J = n*J := by simp
    rw [mul_sum]
    apply le_trans _ (Nat.add_le_add (le_of_eq hr) hw)
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro i hi
    by_cases h : i ∈ bad
    · have hj : (transpose s J i).card ≤ J := (card_le_card (filter_subset _ _)).trans_eq (card_range _)
      simp only [W,ite_eq_left h]
      exact (Nat.mul_le_mul_left _ hj).trans (Nat.le_add_left _ _)
    · simp only [W,ite_eq_right h,Nat.add_zero]
      exact ht _ (mem_range.mp hi) h
  nlinarith only [he,Nat.mul_le_mul_right J hb]

#print axioms grid
#print axioms on_rows
#print axioms sparse_rows
end E68.Crown
