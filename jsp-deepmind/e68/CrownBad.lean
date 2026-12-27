import CrownPack
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
namespace E68.Crown
open Finset Polynomial
noncomputable section
set_option maxHeartbeats 1500000

variable (p : ℕ) [Fact p.Prime]
def chain (a b : ℕ) : Polynomial (ZMod p) :=
  ∏ j ∈ range b, (X + C (↑(a+2+j:ℕ) : ZMod p))
def test (a b t : ℕ) := chain p a (b+1) ^ (t+1) - 1
def screen (h B : ℕ) : Finset (ZMod p) :=
  (range h).biUnion fun a => (range h).biUnion fun b =>
    (range B).biUnion fun t => (test p a b t).roots.toFinset
def bad (n h B : ℕ) := (range n).filter fun i : ℕ => (i : ZMod p) ∈ screen p h B

theorem test_deg (a b t : ℕ) :
    (test p a b t).natDegree = (b+1)*(t+1) := by
  have hc : (chain p a (b+1)).natDegree = b+1 := by
    rw [chain,natDegree_prod_of_monic _ _ (fun j _ => monic_X_add_C _)]
    simp only [natDegree_X_add_C,sum_const,card_range,smul_eq_mul,mul_one]
  rw [test,natDegree_sub_eq_left_of_natDegree_lt]
  · rw [natDegree_pow,hc,Nat.mul_comm]
  rw [natDegree_one,natDegree_pow,hc]
  exact Nat.mul_pos (by omega) (by omega)

def pay (h B : ℕ) := h*(h*(B*(h*B)))

theorem screen_count (h B : ℕ) : (screen p h B).card ≤ pay h B := by
  have hb (a b : ℕ) (lt : b < h) :
      ((range B).biUnion fun t => (test p a b t).roots.toFinset).card ≤ B*(h*B) := by
    apply (card_biUnion_le_card_mul _ _ (h*B) _).trans (by simp)
    intro t ht
    apply ((Multiset.toFinset_card_le _).trans (card_roots' _)).trans
    rw [test_deg]
    exact Nat.mul_le_mul lt (mem_range.mp ht)
  have ha (a : ℕ) : ((range h).biUnion fun b => (range B).biUnion fun t =>
      (test p a b t).roots.toFinset).card ≤ h*(B*(h*B)) := by
    simpa using (card_biUnion_le_card_mul (range h)
      (fun b => (range B).biUnion fun t => (test p a b t).roots.toFinset)
      (B*(h*B)) (fun b h' => hb a b (mem_range.mp h')))
  unfold screen pay
  apply (card_biUnion_le_card_mul _ _ (h*(B*(h*B))) _).trans (by simp)
  exact fun a _ => ha a

theorem bad_count {n : ℕ} (hp : n ≤ p) (h B : ℕ) :
    (bad p n h B).card ≤ pay h B := by
  apply le_trans _ (screen_count p h B)
  apply card_le_card_of_injOn (fun i : ℕ => (i:ZMod p))
  · exact fun _ hi => (mem_filter.mp hi).2
  · intro i hi j hj he
    have hi' := lt_of_lt_of_le (mem_range.mp (mem_filter.mp hi).1) hp
    have hj' := lt_of_lt_of_le (mem_range.mp (mem_filter.mp hj).1) hp
    have hw : i%p = j%p := (ZMod.natCast_eq_natCast_iff i j p).mp he
    simpa [Nat.mod_eq_of_lt hi',Nat.mod_eq_of_lt hj'] using hw

#print axioms test_deg
#print axioms bad_count
end
end E68.Crown
