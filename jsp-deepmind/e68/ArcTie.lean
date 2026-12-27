import ArcCells
import Mathlib.NumberTheory.Divisors
namespace E68.Arc
open Finset
set_option maxHeartbeats 1450000

def tickets (K J : ℕ) := (range J).biUnion (fun j => (K*(j+1)).divisors)

theorem ticket {K e f u J : ℕ} (hk : 0 < K) (he : e < f) (hf : f ≤ e+J)
    (ht : K*e = u*f) : f ∈ tickets K J := by
  have hc : f ∣ K*(f-e) := by
    rw [Nat.mul_sub,ht]
    exact Nat.dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _)
  refine mem_biUnion.mpr ⟨f-e-1,mem_range.mpr (by omega),?_⟩
  rw [show f-e-1+1=f-e by omega,Nat.mem_divisors]
  exact ⟨hc,(Nat.mul_pos hk (by omega)).ne'⟩

theorem tieCount {K D J a P R : ℕ} {s : Finset ℕ} (hk : 0 < K)
    (hr : 0 < R) (hg : 2*(J*P) < D*R)
    (he : ∀ p ∈ s, ∃ e f u : ℕ, D ≤ f ∧ e < f ∧ f ≤ e+J ∧
      K*e=u*f ∧ a ≤ f*p + J*P ∧ f*p ≤ a+J*P) :
    s.card ≤ (∑ j ∈ range J, (K*(j+1)).divisors.card)*R := by
  let V (f : ℕ) := s.filter fun p => D ≤ f ∧ a ≤ f*p + J*P ∧ f*p ≤ a+J*P
  have h1 : s ⊆ (tickets K J).biUnion V := by
    intro p hp
    obtain ⟨e,f,u,hD,h1,h2,h3,h4,h5⟩ := he p hp
    exact mem_biUnion.mpr ⟨f,ticket hk h1 h2 h3,mem_filter.mpr ⟨hp,hD,h4,h5⟩⟩
  apply (card_le_card h1).trans
  apply le_trans _ (Nat.mul_le_mul_right R (show (tickets K J).card ≤ _ from card_biUnion_le))
  apply card_biUnion_le_card_mul
  intro f _
  apply cardGap hr
  intro x hx y hy hxy hR
  obtain ⟨hD,h2,h3⟩ := (mem_filter.mp hx).2
  have h4 := (mem_filter.mp hy).2.2.2
  have h5 := Nat.mul_le_mul hD hR
  rw [Nat.mul_sub] at h5
  omega

#print axioms ticket
#print axioms tieCount
end E68.Arc
