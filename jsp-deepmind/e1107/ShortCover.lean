import ShortEdges
import ShortMiddle
/-! BS：有限四区分割，从粗单类截断上界与长区间下界推出短代表。 -/
namespace Erdos1107.Short
noncomputable section
open Finset
open scoped Classical ArithmeticFunction
variable {G : Type*} [CommGroup G] [Fintype G]

def inside (G : Type*) [Fintype G] (X Y A B : ℝ) : ℝ :=
  (Fintype.card G:ℝ) * ((B*X)*(A*(1+(Real.log X-Real.log Y))))

theorem two_middle (S : Finset (ℕ × ℕ)) {R : ℕ} {c : ℕ → G} {g : G}
    {X Y Z T A B D E : ℝ} (hY : 0 < Y) (hXY : Y ≤ X) (hT : 0 ≤ T) (ht : T*T ≤ X)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hc : ∀ u v, good R u → good R v → c (u*v) = c u*c v)
    (hne : ¬ short R c g Y)
    (hS : ∀ p ∈ S, hit R c g X p.1 p.2 ∧ Z ≤ (p.1:ℝ) ∧ Z ≤ (p.2:ℝ))
    (ha : cap R c (fun u => Λ u) Z X A)
    (hb : cap R c (fun _ => 1) T X B)
    (hd : cap R c (fun u => Λ u) T X D)
    (he : cap R c (fun _ => 1) Z X E) :
    (∑ p ∈ S, Λ p.1) ≤ inside G X Y A B + inside G X Y D E := by
  rw [←sum_filter_add_sum_filter_not S (fun p => (p.1:ℝ) ≤ T)]
  apply add_le_add
  · apply middle _ hY hXY hA hB hc hne _ ha hb
    intro p hp
    obtain ⟨hp1,hp2⟩ := mem_filter.mp hp
    obtain ⟨e,h1,_⟩ := hS p hp1
    exact ⟨e,h1,(le_div_iff₀ (Nat.cast_pos.mpr e.1.1)).mpr
      ((mul_le_mul_of_nonneg_left hp2 hT).trans ht)⟩
  · apply middle _ hY hXY hD hE hc hne _ hd he
    intro p hp
    obtain ⟨hp1,hp2⟩ := mem_filter.mp hp
    obtain ⟨e,_,h2⟩ := hS p hp1
    exact ⟨e,le_of_not_ge hp2,h2.trans ((le_div_iff₀' (Nat.cast_pos.mpr e.1.1)).mpr e.2.2.2)⟩

theorem coverage (S : Finset (ℕ × ℕ)) {R : ℕ} {c : ℕ → G} {g : G}
    {X Y Z T U A B D E K J M N : ℝ} (hY : 0 < Y) (hXY : Y ≤ X)
    (hT : 0 ≤ T) (ht : T*T ≤ X) (hU : 0 ≤ U) (hu : U*Z ≤ X)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hE : 0 ≤ E) (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hc : ∀ u v, good R u → good R v → c (u*v) = c u*c v)
    (hS : ∀ p ∈ S, hit R c g X p.1 p.2)
    (ha : cap R c (fun u => Λ u) Z X A)
    (hb : cap R c (fun _ => 1) T X B)
    (hd : cap R c (fun u => Λ u) T X D)
    (he : cap R c (fun _ => 1) Z X E)
    (hk : cap R c (fun _ => 1) U X K)
    (hj : cap R c (fun u => Λ u) U X J)
    (hm : recipCap R (fun u => Λ u) Z M)
    (hn : recipCap R (fun _ => 1) Z N)
    (hmass : K*X*M + (J*X*N + (inside G X Y A B + inside G X Y D E)) <
        ∑ p ∈ S, Λ p.1) :
    short R c g Y := by
  by_contra hne
  apply (not_le.mpr hmass)
  have hX := hY.le.trans hXY
  rw [←sum_filter_add_sum_filter_not S (fun p => (p.1:ℝ) ≤ Z)]
  apply add_le_add
  · apply edge_left (g := g) _ hX hU hK hu _ hk hm
    intro p hp
    exact ⟨hS p (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  · rw [←sum_filter_add_sum_filter_not _ (fun p => (p.2:ℝ) ≤ Z)]
    apply add_le_add
    · apply edge_right (g := g) _ hX hU hJ hu _ hj hn
      intro p hp
      exact ⟨hS p (mem_filter.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
    · apply two_middle _ hY hXY hT ht hA hB hD hE hc hne _ ha hb hd he
      intro p hp
      obtain ⟨h1,h2⟩ := mem_filter.mp hp
      obtain ⟨h3,h4⟩ := mem_filter.mp h1
      exact ⟨hS p h3,le_of_not_ge h4,le_of_not_ge h2⟩

#print axioms two_middle
#print axioms coverage
end
end Erdos1107.Short
