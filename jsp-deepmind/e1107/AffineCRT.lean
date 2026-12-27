import AffineLocal
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
/-! 允许混合次数、重复行及任意重叠分母；一次 CRT 同时实现任意多条原义证书。 -/
namespace Erdos1107.Affine
noncomputable section
open Nat Finset
open scoped Classical

def support (A : Finset Part) : Finset ℕ := A.biUnion Part.primes
def height (A : Finset Part) (p : ℕ) : ℕ := A.sup (fun z => z.depth p)
def period (A : Finset Part) := ∏ p ∈ support A, p ^ height A p
def admissible (A : Finset Part) :=
  ∀ p ∈ support A, ∃ y : ℕ, ∀ z ∈ A, fits p z.r z.d (z.num y)

theorem prime_support {A : Finset Part} {p : ℕ} (hp : p ∈ support A) : p.Prime := by
  obtain ⟨z,_,h⟩ := mem_biUnion.mp hp
  exact (mem_primeFactors.mp h).1

theorem simultaneous {A : Finset Part} (ha : admissible A) :
    0 < period A ∧ ∃ x : ℕ, ∀ t : ℕ, ∀ z ∈ A,
      z.d ∣ z.num (x+period A*t) ∧ Full z.r (z.value (x+period A*t)) := by
  let P := support A
  let m : ℕ → ℕ := fun p => p ^ height A p
  have hm : ∀ p ∈ P, m p ≠ 0 := fun _ hp => pow_ne_zero _ (prime_support hp).ne_zero
  have hcop : Set.Pairwise (↑P : Set ℕ) (fun i j => (m i).Coprime (m j)) := by
    intro i hi j hj hij
    exact ((coprime_primes (prime_support hi) (prime_support hj)).mpr hij).pow _ _
  have pos : period A ≠ 0 := prod_ne_zero_iff.mpr hm
  refine ⟨Nat.pos_of_ne_zero pos,?_⟩
  have he : ∀ p, ∃ y : ℕ, p ∈ P → ∀ z ∈ A, fits p z.r z.d (z.num y) := by
    intro p
    by_cases hp : p ∈ P
    · obtain ⟨y,h⟩ := ha p hp
      exact ⟨y,fun _ => h⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose y hyv using he
  obtain ⟨x,hx⟩ := chineseRemainderOfFinset y m P hm hcop
  refine ⟨x,fun t z hz => of_fits z.hd (z.pos _) fun p pp => ?_⟩
  by_cases hp : p ∈ P
  · have hpm : m p ∣ period A := dvd_prod_of_mem m hp
    have h0 : period A*t ≡ 0 [MOD m p] :=
      modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hpm _)
    have h1 : x+period A*t ≡ y p [MOD m p] := by
      simpa only [add_zero] using (hx p hp).add h0
    exact z.lift (show z.depth p ≤ height A p from le_sup (f := fun z => z.depth p) hz)
      h1 (hyv p hp z hz)
  · exact z.away pp (fun h => hp (mem_biUnion.mpr ⟨z,hz,h⟩)) _

def RowSum (L : List Part) (x : ℕ) := (L.map (fun z => z.value x)).sum

theorem original_lanes {A : Finset Part} (ha : admissible A) :
    0 < period A ∧ ∃ x : ℕ, ∀ (t r : ℕ) (L : List Part), L.length ≤ r+1 →
      (∀ z ∈ L, z ∈ A ∧ z.r = r) →
      SumOfRPowerful r (RowSum L (x+period A*t)) := by
  obtain ⟨hp,x,hx⟩ := simultaneous ha
  refine ⟨hp,x,?_⟩
  intro t r L hl he
  refine ⟨L.map (fun z => z.value (x+period A*t)),by simpa using hl,?_,rfl⟩
  intro v hv
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
  rw [←(he z hz).2]
  exact (hx t z (he z hz).1).2

#print axioms prime_support
#print axioms simultaneous
#print axioms original_lanes
end
end Erdos1107.Affine
