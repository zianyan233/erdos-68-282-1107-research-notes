import Block
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Finset.Card

namespace E68.Layers
open Nat Finset

private theorem gcdProdDvd (s : Finset ℕ) (u : ℕ) :
    Nat.gcd (∏ i ∈ s, d i) u ∣ ∏ i ∈ s, Nat.gcd (d i) u := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (gcdProd _ _ _).trans (Nat.mul_dvd_mul_left _ ih)

private theorem gcdBound {a b w x : ℕ} (s : Finset ℕ)
    (hx : x ∉ s) (ha : 2 ≤ a) (hb : 1 ≤ b) (hx' : a ≤ x ∧ x ≤ b ∧ x ≤ a+w)
    (hs : ∀ i ∈ s, a ≤ i ∧ i ≤ b ∧ i ≤ a+w) :
    Nat.gcd (∏ i ∈ s, d i) (d x) ≤ (b^w)^s.card := by
  have hp := dpos (by omega : 2 ≤ x)
  have ht := Nat.le_of_dvd (Finset.prod_pos (s:=s)
    (fun i _ => Nat.gcd_pos_of_pos_right (d i) hp)) (gcdProdDvd s (d x))
  apply ht.trans
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod -- only natural products
  intro i hi
  obtain ⟨h1,h2,h3⟩ := hs i hi
  have h4 : i ≠ x := by rintro rfl; exact hx hi
  rcases lt_or_gt_of_ne h4 with hl|hl
  · exact (gapGcd (by omega) hl).trans ((Nat.pow_le_pow_left hx'.2.1 _).trans
      (Nat.pow_le_pow_right hb (by omega)))
  · rw [Nat.gcd_comm]
    exact (gapGcd (by omega) hl).trans ((Nat.pow_le_pow_left h2 _).trans
      (Nat.pow_le_pow_right hb (by omega)))

def tri : ℕ → ℕ
  | 0 => 0
  | n+1 => tri n + n

theorem triExact (n : ℕ) : 2 * tri n + n = n*n := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    rw [tri]
    nlinarith

private theorem subsetFactor {M a b w : ℕ} (s : Finset ℕ) (_hM : 0 < M) (ha : 2 ≤ a)
    (hb : 1 ≤ b) (hs : ∀ i ∈ s, a ≤ i ∧ i ≤ b ∧ i ≤ a+w ∧ d i ∣ M) :
    ∃ u : ℕ, u ∣ M ∧ u ∣ ∏ i ∈ s, d i ∧
      (∏ i ∈ s, d i) ≤ u * (b^w)^(tri s.card) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_dvd _, one_dvd _, by simp [tri]⟩
  | insert x s hx ih =>
    have hs' := fun i hi => hs i (Finset.mem_insert_of_mem hi)
    obtain ⟨u,hu,hu',hu''⟩ := ih hs'
    obtain ⟨h1,h2,h3,hd⟩ := hs x (by simp)
    have hg := (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (dpos (by omega : 2 ≤ x)))
      (Nat.gcd_dvd_gcd_of_dvd_left (d x) hu')).trans
        (gcdBound s hx ha hb ⟨h1,h2,h3⟩ fun i hi => by have := hs' i hi; tauto)
    refine ⟨Nat.lcm u (d x), Nat.lcm_dvd hu hd, ?_, ?_⟩
    · rw [Finset.prod_insert hx]
      exact Nat.lcm_dvd (hu'.trans (Nat.dvd_mul_left _ _)) (Nat.dvd_mul_right _ _)
    · rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx,tri,pow_add]
      calc
        _ ≤ d x * (u * (b^w)^(tri s.card)) := Nat.mul_le_mul_left _ hu''
        _ = u * d x * (b^w)^(tri s.card) := by ring
        _ = Nat.gcd u (d x) * Nat.lcm u (d x) * (b^w)^(tri s.card) := by rw [Nat.gcd_mul_lcm]
        _ ≤ (b^w)^s.card * Nat.lcm u (d x) * (b^w)^(tri s.card) := by gcongr
        _ = _ := by ring

theorem skips {M a b w : ℕ} (s : Finset ℕ) (hM : 0 < M) (ha : 2 ≤ a)
    (hb : 1 ≤ b) (hs : ∀ i ∈ s, a ≤ i ∧ i ≤ b ∧ i ≤ a+w ∧ d i ∣ M) :
    d a ^ s.card ≤ M * b^(w*tri s.card) := by
  obtain ⟨u, hu, _, hp⟩ := subsetFactor s hM ha hb hs
  have hh : d a ^ s.card ≤ ∏ i ∈ s, d i := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    intro i hi
    exact Nat.sub_le_sub_right (Nat.factorial_le (hs i hi).1) _
  rw [pow_mul]
  exact hh.trans (hp.trans <| Nat.mul_le_mul_right _ (Nat.le_of_dvd hM hu))

#print axioms triExact
#print axioms skips
end E68.Layers
