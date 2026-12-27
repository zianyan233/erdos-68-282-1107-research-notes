import CrownLoss
import BinOriginal
namespace E68.Crown
open Finset E68.Hyper
noncomputable section
set_option maxHeartbeats 1600000
variable {p : ℕ} [Fact p.Prime] {i k : ℕ}
def band (p i k : ℕ) := (range (i+1)).image fun j => (p+j,k)

theorem highest (hp9 : 9 ≤ p) (hi : i < p) (hk : 0 < k)
    {s : Finset (ℕ × ℕ)} (hs : band p i k ⊆ s)
    (he : ∀ x ∈ s, x ∉ band p i k → x.2*multiplicity p x.1.factorial < k) :
    multiplicity p (∑ x ∈ s,atom x).den = k ↔ Z p i k ≠ 0 := by
  have h1 : ∑ x ∈ band p i k, atom x = ridge p i k := by
    rw [band,sum_image]
    · rfl
    intro a _ b _ h
    simpa using h
  have h2 : multiplicity p (∑ x ∈ s \ band p i k,atom x).den < k := by
    apply otherBound hk
    intro x hx
    rw [atomMult]
    exact he x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
  rw [←sum_sdiff hs,add_comm,h1]
  exact iff_Z hp9 hi h2

theorem AH {m X t : ℕ} (hp9 : 9 ≤ p) (hm : m < p) (hi : i < p) (hk : 0 < k)
    (hL : X^(t-1) < p.factorial^k) (hU : (p+i).factorial^k ≤ X^t)
    (hK : X^t < p.factorial^(k+1)) (hI : X^t < (p+i+1).factorial^k)
    (hV : ∀ n l : ℕ, 2*p ≤ n → n.factorial^l ≤ X^t → l*multiplicity p n.factorial < k) :
    multiplicity p (∑ x ∈ Bins.group m X t,atom x).den = k ↔ Z p i k ≠ 0 := by
  apply highest hp9 hi hk
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have hi' := mem_range.mp hj
    refine mem_filter.mpr ⟨mem_grid.mpr ⟨by omega,hk,?_⟩,show m < p+j by omega,?_⟩
    · exact le_trans (Nat.pow_le_pow_left (Nat.factorial_le (by omega)) _) hU
    exact lt_of_lt_of_le hL (Nat.pow_le_pow_left (Nat.factorial_le (by omega)) _)
  rintro ⟨n,l⟩ hx h
  have he := (mem_grid.mp (mem_filter.mp hx).1).2.2
  change l*multiplicity p n.factorial < k
  by_cases h' : 2*p ≤ n
  · exact hV n l h' he
  by_cases hn : n < p
  · rw [belowPrime hn,mul_zero];exact hk
  have hu : multiplicity p n.factorial = 1 := by
    have hh := prime_block (p:=p) (i:=n-p) (by omega) hp9
    rwa [show p+(n-p)=n by omega] at hh
  rw [hu,mul_one]
  by_contra! hh
  have hle : l = k := by
    by_contra! hz
    apply not_le_of_gt hK
    apply le_trans _ he
    exact (Nat.pow_le_pow_left (Nat.factorial_le (by omega : p ≤ n)) _).trans
      (Nat.pow_le_pow_right (Nat.factorial_pos n) (by omega))
  have hh' : n ≤ p+i := by
    by_contra! hz
    subst l
    exact not_le_of_gt hI ((Nat.pow_le_pow_left (Nat.factorial_le hz) _).trans he)
  exact h (mem_image.mpr ⟨n-p,mem_range.mpr (by omega),
    Prod.ext (show p+(n-p)=n by omega) hle.symm⟩)

#print axioms highest
#print axioms AH
end
end E68.Crown
