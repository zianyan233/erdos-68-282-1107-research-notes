import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import FormalConjecturesForMathlib.Data.Nat.Full

/-! 双曲截断的分母障碍。p≥11 即可。 -/
namespace E68.Hyper
open Nat

theorem doubleBlock (m : ℕ) (hm : 8 ≤ m) :
    (m+2).factorial ^ 2 ≤ (m+m).factorial := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h : (m+3)^2 ≤ (m+m+2)*(m+m+1) := by nlinarith
    rw [show m+1+2=m+2+1 by omega, show m+1+(m+1)=m+m+1+1 by omega,
        Nat.factorial_succ (m+2), Nat.factorial_succ (m+m+1),
        Nat.factorial_succ (m+m), mul_pow, ← mul_assoc]
    exact Nat.mul_le_mul h ih

theorem ascMono {a b : ℕ} (h : a ≤ b) (k : ℕ) :
    a.ascFactorial k ≤ b.ascFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ]
    exact Nat.mul_le_mul (by omega) ih

theorem manyBlocks (m v : ℕ) (hm : 8 ≤ m) (hv : 2 ≤ v) :
    (m+2).factorial ^ v ≤ (m*v).factorial := by
  induction v, hv using Nat.le_induction with
  | base => simpa only [Nat.mul_two] using doubleBlock m hm
  | succ v hv ih =>
    have h := doubleBlock m hm
    rw [← Nat.factorial_mul_ascFactorial m m] at h
    have ha : m.factorial ≤ (m+1).ascFactorial m := by
      simpa only [Nat.one_ascFactorial] using ascMono (show 1 ≤ m+1 by omega) m
    have hb : (m+2).factorial ≤ (m+1).ascFactorial m := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      rw [Nat.pow_two ((m+1).ascFactorial m)]
      exact h.trans (Nat.mul_le_mul_right _ ha)
    have hc : m ≤ m*v := Nat.le_mul_of_pos_right m (by omega)
    rw [pow_succ, Nat.mul_succ, ← Nat.factorial_mul_ascFactorial (m*v) m]
    exact Nat.mul_le_mul ih (hb.trans (ascMono (show m+1 ≤ m*v+1 by omega) m))

variable {p : ℕ} [hp : Fact p.Prime]

theorem factGap {n : ℕ} (hp9 : 9 ≤ p) (hn : p < n) :
    (p+1).factorial ^ multiplicity p n.factorial ≤ n.factorial := by
  have h := sub_one_mul_multiplicity_factorial_lt_of_ne_zero p (show n ≠ 0 by omega)
  rcases lt_or_ge (multiplicity p n.factorial) 2 with ht | ht
  · exact (Nat.pow_le_pow_right (Nat.factorial_pos _) (by omega : multiplicity p n.factorial ≤ 1)).trans
      (by rw [pow_one]; exact Nat.factorial_le hn)
  · have h' := manyBlocks (p-1) (multiplicity p n.factorial) (by omega) ht
    rw [show p-1+2=p+1 by omega] at h'
    exact h'.trans (Nat.factorial_le h.le)

theorem atPrime (hp9 : 9 ≤ p) : multiplicity p p.factorial = 1 := by
  have h := sub_one_mul_multiplicity_factorial_lt_of_ne_zero p (show p ≠ 0 by omega)
  have hl := one_le_multiplicity_of_dvd (Nat.factorial_ne_zero p)
    (Nat.dvd_factorial (by omega : 0 < p) (le_refl p))
  by_contra he
  have h2 := Nat.mul_le_mul_left (p-1) (show 2 ≤ multiplicity p p.factorial by omega)
  omega

theorem belowPrime {n : ℕ} (hn : n < p) : multiplicity p n.factorial = 0 := by
  by_cases h0 : n = 0
  · simp [h0]
  have h := sub_one_mul_multiplicity_factorial_lt_of_ne_zero p h0
  by_contra he
  have h1 := Nat.mul_le_mul_left (p-1) (show 1 ≤ multiplicity p n.factorial by omega)
  omega

def atom (i : ℕ × ℕ) : ℚ := (↑(i.1.factorial ^ i.2) : ℚ)⁻¹

theorem atomMult (p : ℕ) [Fact p.Prime] (i : ℕ × ℕ) :
    multiplicity p (atom i).den = i.2 * multiplicity p i.1.factorial := by
  simp [atom, Rat.den_inv, Nat.factorial_ne_zero, Nat.multiplicity_pow]

theorem multBound {x y z : ℚ} (h : z.den ∣ Nat.lcm x.den y.den) :
    multiplicity p z.den ≤ max (multiplicity p x.den) (multiplicity p y.den) := by
  have hx := (Rat.den_pos x).ne'
  have hy := (Rat.den_pos y).ne'
  have ht := (Nat.factorization_le_iff_dvd (Rat.den_pos z).ne'
    (Nat.lcm_ne_zero hx hy)).mpr h
  rw [Nat.factorization_lcm hx hy] at ht
  have htp := ht p
  simpa only [Finsupp.sup_apply, Nat.factorization_def _ hp.out] using htp

theorem otherBound {K : ℕ} (hK : 0 < K) (s : Finset (ℕ × ℕ))
    (h : ∀ i ∈ s, multiplicity p (atom i).den < K) :
    multiplicity p (∑ i ∈ s, atom i).den < K := by
  induction s using Finset.induction_on with
  | empty => simpa using hK
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    apply lt_of_le_of_lt (multBound (p := p) (Rat.add_den_dvd_lcm _ _))
    exact max_lt (h a (Finset.mem_insert_self _ _))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- 允许任意选择，主项存在、同列无更大幂、高列不越界即可。 -/
theorem isolated {K : ℕ} (hp9 : 9 ≤ p) (hK : 0 < K) (s : Finset (ℕ × ℕ))
    (hm : (p,K) ∈ s)
    (hs : ∀ i ∈ s, i.1 = p → i.2 ≤ K)
    (hb : ∀ i ∈ s, p < i.1 → i.1.factorial ^ i.2 < (p+1).factorial ^ K) :
    multiplicity p (∑ i ∈ s, atom i).den = K := by
  have ht : multiplicity p (atom (p,K)).den = K := by
    rw [atomMult]
    simp [atPrime hp9]
  have hl : multiplicity p (∑ i ∈ s.erase (p,K), atom i).den < K := by
    apply otherBound hK
    rintro ⟨n,k⟩ hi
    obtain ⟨hne,hin⟩ := Finset.mem_erase.mp hi
    rw [atomMult]
    change k * multiplicity p n.factorial < K
    rcases lt_trichotomy n p with hn | hn | hn
    · simpa only [belowPrime hn, mul_zero] using hK
    · subst n
      rw [atPrime hp9, mul_one]
      have hu : k ≤ K := hs (p,k) hin rfl
      exact lt_of_le_of_ne hu (fun he => hne (by rw [he]))
    · have hu : n.factorial ^ k < (p+1).factorial ^ K := hb (n,k) hin hn
      by_contra! he
      apply (not_le_of_gt hu)
      apply (Nat.pow_le_pow_right (Nat.factorial_pos _) he).trans
      rw [Nat.mul_comm k, Nat.pow_mul]
      exact Nat.pow_le_pow_left (factGap hp9 hn) _
  let r := ∑ i ∈ s.erase (p,K), atom i
  let a := atom (p,K)
  rw [← Finset.sum_erase_add s atom hm]
  have h1 := multBound (p:=p) (Rat.add_den_dvd_lcm r a)
  have h2 := multBound (p:=p) (Rat.sub_den_dvd_lcm (r+a) r)
  rw [add_sub_cancel_left] at h2
  change multiplicity p a.den = K at ht
  change multiplicity p r.den < K at hl
  change multiplicity p (r+a).den = K
  omega

#print axioms factGap
#print axioms isolated
end E68.Hyper
