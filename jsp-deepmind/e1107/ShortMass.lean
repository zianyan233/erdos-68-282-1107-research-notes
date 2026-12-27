import ShortCover
/-! BS：将正整数对数计数精确重排为前面用的加权点对。 -/
namespace Erdos1107.Short
noncomputable section
open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction
variable {G : Type*} [CommGroup G]

def pairs (W : Finset ℕ) := W.biUnion Nat.divisorsAntidiagonal

theorem log_mass (W : Finset ℕ) :
    (∑ p ∈ pairs W, Λ p.1) = ∑ m ∈ W, Real.log m := by
  unfold pairs
  rw [sum_biUnion]
  · refine sum_congr rfl fun m _ => ?_
    rw [Nat.sum_divisorsAntidiagonal (fun u _ => Λ u)]
    exact vonMangoldt_sum
  · intro a _ b _ h
    refine disjoint_left.mpr fun p hp hq => h ?_
    exact (Nat.mem_divisorsAntidiagonal.mp hp).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hq).1

theorem pairs_hit {R : ℕ} {c : ℕ → G} {g : G} {X : ℝ}
    (hc : ∀ u v, good R u → good R v → c (u*v) = c u*c v)
    {W : Finset ℕ} (hw : ∀ m ∈ W, good R m ∧ c m = g ∧ (m:ℝ) ≤ X) :
    ∀ p ∈ pairs W, hit R c g X p.1 p.2 := by
  intro p hp
  obtain ⟨m,hm,hp'⟩ := mem_biUnion.mp hp
  obtain ⟨e,_⟩ := Nat.mem_divisorsAntidiagonal.mp hp'
  subst m
  obtain ⟨⟨h0,h1⟩,h2,h3⟩ := hw _ hm
  obtain ⟨hu,hv⟩ := Nat.coprime_mul_iff_left.mp h1
  have ha : good R p.1 := ⟨Nat.pos_of_mul_pos_right h0,hu⟩
  have hb : good R p.2 := ⟨Nat.pos_of_mul_pos_left h0,hv⟩
  exact ⟨ha,hb,(hc _ _ ha hb).symm.trans h2,by simpa only [Nat.cast_mul] using h3⟩

#print axioms log_mass
#print axioms pairs_hit
end
end Erdos1107.Short
