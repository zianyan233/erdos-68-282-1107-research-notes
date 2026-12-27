import Local
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
/-! 正 r-full 与各列 r+j 次幂的唯一标准形。 -/
namespace Erdos1107.Kernel
open Nat Finset

def mono {r : ℕ} (z : Fin r → ℕ) : ℕ := ∏ j, z j ^ (r+j.val)

def slot {r : ℕ} (e : ℕ) (j : Fin r) : ℕ :=
  (if j.val = 0 then e/r - (if e%r=0 then 0 else 1) else 0) +
  (if j.val = e%r ∧ j.val ≠ 0 then 1 else 0)

def row (r n : ℕ) (j : Fin r) : ℕ := ∏ p ∈ n.primeFactors, p ^ slot (n.factorization p) j

/-- 主列不受限，其余列的乘积无平方因子。 -/
def Normal {r : ℕ} (z : Fin r → ℕ) : Prop :=
  (∀ j, z j ≠ 0) ∧ ∀ p : ℕ, ∀ i j : Fin r, i.val ≠ 0 → j.val ≠ 0 →
    (z i).factorization p ≠ 0 → (z j).factorization p ≠ 0 →
    i=j ∧ (z i).factorization p=1

lemma slot_zero {r : ℕ} (j : Fin r) : slot 0 j = 0 := by
  by_cases h : j.val = 0 <;> simp [slot,h]

lemma row_nz {r n : ℕ} (j : Fin r) : row r n j ≠ 0 := by
  exact prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (mem_primeFactors.mp hp).1.ne_zero

lemma row_ord {r n : ℕ} (p : ℕ) (j : Fin r) :
    (row r n j).factorization p = slot (n.factorization p) j := by
  unfold row
  rw [factorization_prod_apply (fun q hq => pow_ne_zero _ (mem_primeFactors.mp hq).1.ne_zero)]
  by_cases hp : p ∈ n.primeFactors
  · rw [sum_eq_single_of_mem p hp]
    · exact factorization_pow_self (mem_primeFactors.mp hp).1
    intro q hq hne
    have hq' := (mem_primeFactors.mp hq).1
    have h : ¬ p ∣ q ^ slot (n.factorization q) j := by
      intro h
      have pp := (mem_primeFactors.mp hp).1
      exact hne ((prime_dvd_prime_iff_eq pp hq').mp (pp.dvd_of_dvd_pow h)).symm
    exact factorization_eq_zero_of_not_dvd h
  · have hn : n.factorization p = 0 := by
      by_contra ne
      exact hp (by simpa using (show p ∈ n.factorization.support from Finsupp.mem_support_iff.mpr ne))
    rw [hn,slot_zero]
    apply sum_eq_zero
    intro q hq
    rw [factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    have hne : q ≠ p := by intro h; exact hp (h ▸ hq)
    have hq' := (mem_primeFactors.mp hq).1
    have h0 : q.factorization p = 0 := by
      by_contra h
      exact hne (hq'.eq_of_factorization_pos h)
    rw [h0,mul_zero]

theorem row_normal (r n : ℕ) : Normal (row r n) := by
  refine ⟨fun j => row_nz j,?_⟩
  intro p i j hi hj hi' hj'
  simp [row_ord,slot,hi,hj] at hi' hj' ⊢
  exact ⟨Fin.ext (hi'.trans hj'.symm),hi'⟩

lemma mono_ord {r : ℕ} {z : Fin r → ℕ} (hz : ∀ i, z i ≠ 0) (p : ℕ) :
    (mono z).factorization p = ∑ j, (r+j.val) * (z j).factorization p := by
  unfold mono
  rw [factorization_prod_apply (fun i _ => pow_ne_zero _ (hz i))]
  simp [factorization_pow,Finsupp.smul_apply,smul_eq_mul]

lemma slots_sum {r e : ℕ} (hr : 0 < r) (he : e = 0 ∨ r ≤ e) :
    (∑ j : Fin r, (r+j.val) * slot e j) = e := by
  rcases he with rfl|he
  · simp [slot_zero]
  let i : Fin r := ⟨0,hr⟩
  let t : Fin r := ⟨e%r,Nat.mod_lt _ hr⟩
  have hq : 1 ≤ e/r := (Nat.le_div_iff_mul_le hr).mpr (by simpa)
  have h := Nat.mod_add_div e r
  have ht (j : Fin r) : j.val = e%r ↔ j=t := ⟨fun h => Fin.ext h,fun h => by rw [h]⟩
  have hi (j : Fin r) : j.val = 0 ↔ j=i := ⟨fun h => Fin.ext h,fun h => by rw [h]⟩
  have ht' (j : Fin r) : (j.val = e%r ∧ j.val ≠ 0) ↔ (j=t ∧ e%r ≠ 0) := by
    rw [← ht]; omega
  simp only [slot,mul_add,sum_add_distrib,ht',hi,ite_and,mul_ite,mul_zero,
    sum_ite_eq',mem_univ,ite_true]
  change (r+0) * (e/r - (if e%r=0 then 0 else 1)) +
    (if e%r≠0 then (r+e%r)*1 else 0) = e
  rw [add_zero,mul_one]
  split
  · rename_i h0; simp [h0] at h ⊢; exact h
  · rw [Nat.mul_sub_left_distrib,mul_one]
    have hh := Nat.mul_le_mul_left r hq
    rw [mul_one] at hh
    omega

lemma mono_nz {r : ℕ} {z : Fin r → ℕ} (hz : ∀ i, z i ≠ 0) : mono z ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hz i)

theorem mono_row {r n : ℕ} (hr : 0 < r) (hn : n ≠ 0) (hf : Full r n) :
    mono (row r n) = n := by
  apply eq_of_factorization_eq (mono_nz (row_normal r n).1) hn
  intro p
  rw [mono_ord (row_normal r n).1]
  simp only [row_ord]
  apply slots_sum hr
  by_cases h : n.factorization p = 0
  · exact Or.inl h
  have hp : p ∈ n.primeFactors := by
    simpa using (show p ∈ n.factorization.support from Finsupp.mem_support_iff.mpr h)
  exact Or.inr (((mem_primeFactors.mp hp).1.pow_dvd_iff_le_factorization hn).mp (hf p hp))

theorem full_mono {r : ℕ} (z : Fin r → ℕ) : Full r (mono z) := by
  unfold mono
  generalize (univ : Finset (Fin r)) = s
  induction s using Finset.induction_on with
  | empty => simpa using Full.one_right r
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact full_mul (full_of_le_full r _ (Nat.le_add_right r _) (full_pow _ _)) ih

lemma normal_recover {r : ℕ} (hr : 0 < r) (f : Fin r → ℕ)
    (hf : ∀ i j : Fin r, i.val ≠ 0 → j.val ≠ 0 → f i ≠ 0 → f j ≠ 0 → i=j ∧ f i=1)
    (j : Fin r) :
    slot (∑ t : Fin r, (r+t.val)*f t) j = f j := by
  let i : Fin r := ⟨0,hr⟩
  have hi (t : Fin r) : t.val = 0 ↔ t=i := ⟨fun h => Fin.ext h,fun h => by rw [h]⟩
  by_cases ht : ∃ t : Fin r, t.val ≠ 0 ∧ f t ≠ 0
  · obtain ⟨t,ht,ht'⟩ := ht
    have h1 := (hf t t ht ht ht' ht').2
    have hi' : t ≠ i := fun h => ht ((hi t).mpr h)
    have hz (k : Fin r) (hki : k≠i) (hkt : k≠t) : f k=0 := by
      by_contra h
      exact hkt (hf k t (fun hh => hki ((hi k).mp hh)) ht h ht').1
    have hs : (∑ k : Fin r, (r+k.val)*f k) = t.val + r*(f i+1) := by
      rw [←add_sum_erase _ _ (mem_univ i),sum_eq_single_of_mem t (mem_erase.mpr ⟨hi',mem_univ _⟩)]
      · rw [h1]
        change (r+0)*f i+(r+t.val)*1 = _
        ring
      · intro k hk hkt
        rw [hz k (mem_erase.mp hk).1 hkt,mul_zero]
    rw [hs,slot,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt t.isLt,
        Nat.add_mul_div_left _ _ hr,Nat.div_eq_of_lt t.isLt]
    by_cases hji : j=i
    · subst j
      simp [show i.val=0 from rfl,ht]
    by_cases hjt : j=t
    · subst j; simp [h1,ht]
    · have hne : j.val ≠ t.val := fun h => hjt (Fin.ext h)
      simp [hi j,hji,hne,hz j hji hjt]
  · push Not at ht
    have hs : (∑ k : Fin r, (r+k.val)*f k) = r*f i := by
      rw [sum_eq_single_of_mem i (mem_univ _)]
      · simp [i]
      · intro k _ hki
        rw [ht k (fun h => hki ((hi k).mp h)),mul_zero]
    rw [hs,slot,Nat.mul_div_cancel_left _ hr,Nat.mul_mod_right]
    by_cases hji : j=i
    · subst j; simp [i]
    · have hne : j.val ≠ 0 := fun h => hji ((hi j).mp h)
      simp [hne,ht j hne]

theorem row_mono {r : ℕ} (hr : 0 < r) {z : Fin r → ℕ} (hz : Normal z) :
    row r (mono z) = z := by
  funext j
  apply eq_of_factorization_eq (row_nz j) (hz.1 j)
  intro p
  rw [row_ord,mono_ord hz.1]
  exact normal_recover hr (fun i => (z i).factorization p) (hz.2 p) j

theorem full_iff_unique_row {r n : ℕ} (hr : 0 < r) :
    (n ≠ 0 ∧ Full r n) ↔ ∃! z : Fin r → ℕ, Normal z ∧ mono z=n := by
  constructor
  · rintro ⟨hn,hf⟩
    refine ⟨row r n,⟨row_normal r n,mono_row hr hn hf⟩,?_⟩
    rintro z ⟨hz,rfl⟩
    exact (row_mono hr hz).symm
  · rintro ⟨z,⟨hz,rfl⟩,_⟩
    exact ⟨mono_nz hz.1,full_mono _⟩

#print axioms mono_row
#print axioms full_mono
#print axioms row_mono
#print axioms full_iff_unique_row
end Erdos1107.Kernel
