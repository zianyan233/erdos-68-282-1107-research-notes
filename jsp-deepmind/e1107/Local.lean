import FormalConjecturesForMathlib.Data.Nat.Full
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-! #1107：使用原定义。这里的结论仅为同余覆盖。 -/
namespace Erdos1107
open Nat Filter
def SumOfRPowerful (r n : ℕ) : Prop :=
  ∃ s : List ℕ, s.length ≤ r + 1 ∧ (∀ x ∈ s, Nat.Full r x) ∧ s.sum = n

def OriginalGoal : Prop := ∀ r ≥ 2, ∀ᶠ n in atTop, SumOfRPowerful r n

lemma full_mul {r a b : ℕ} (ha : Full r a) (hb : Full r b) : Full r (a*b) := by
  intro p hp
  obtain ⟨pp, pd, hn⟩ := mem_primeFactors.mp hp
  obtain ⟨an,bn⟩ := mul_ne_zero_iff.mp hn
  rcases pp.dvd_mul.mp pd with h|h
  · exact dvd_mul_of_dvd_left (ha p (mem_primeFactors.mpr ⟨pp,h,an⟩)) b
  · exact dvd_mul_of_dvd_right (hb p (mem_primeFactors.mpr ⟨pp,h,bn⟩)) a

lemma full_pow (a r : ℕ) : Full r (a^r) := by
  intro p hp
  obtain ⟨pp, pd, _⟩ := mem_primeFactors.mp hp
  exact pow_dvd_pow_of_dvd (pp.dvd_of_dvd_pow pd) r

lemma small_rep {q : ℕ} (hq : 0 < q) (t : ℕ) :
    ∃ x, 0 < x ∧ x ≤ q ∧ x ≡ t [MOD q] := by
  by_cases ht : t % q = 0
  · exact ⟨q, hq, le_rfl, (show q % q = t % q by rw [ht, mod_self])⟩
  · exact ⟨t % q, Nat.pos_of_ne_zero ht, (mod_lt t hq).le, mod_modEq t q⟩

/-- 模 q 的任意单位有正 r-full 代表；给出大小界并可避开额外素因子。 -/
lemma unit_full {t q : ℕ} (hq : 0 < q) (ht : t.Coprime q) (r : ℕ) :
    ∃ x, 0 < x ∧ x ≤ q^(2*r+1) ∧ Full r x ∧ x ≡ t [MOD q] := by
  obtain ⟨u,hu,huq,e⟩ := small_rep hq t
  have h : u.Coprime q := e.gcd_eq.trans ht
  obtain ⟨k, hk, hk'⟩ := chineseRemainder h 0 1
  obtain ⟨w,rfl⟩ := modEq_zero_iff_dvd.mp hk
  obtain ⟨v,hv,hvq,f⟩ := small_rep hq w
  have g : u*v ≡ 1 [MOD q] := (f.mul_left u).trans hk'
  refine ⟨u^(r+1)*v^r, Nat.mul_pos (Nat.pow_pos hu) (Nat.pow_pos hv), ?_, ?_, ?_⟩
  · rw [show 2*r+1=r+1+r by omega, pow_add q (r+1) r]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left huq _) (Nat.pow_le_pow_left hvq _)
  · exact full_mul (full_of_le_full r _ (Nat.le_succ _) (full_pow u (r+1))) (full_pow v r)
  · rw [_root_.pow_succ', mul_assoc, ← mul_pow]
    exact ((g.pow r).mul_left u).trans (by simpa using e)

lemma avoid {q : ℕ} (hq : 0 < q) (f : ℕ → ℕ) :
    ∃ a, 0 < a ∧ a ≤ q ∧ ∀ p, p.Prime → p ∣ q → a ≡ f p [MOD p] := by
  have hs : ∀ p ∈ q.primeFactors, p ≠ 0 := fun p hp => (mem_primeFactors.mp hp).1.ne_zero
  have ht : Set.Pairwise (↑q.primeFactors : Set ℕ) (fun p u => p.Coprime u) := by
    intro p hp u hu hpu
    exact (coprime_primes (mem_primeFactors.mp hp).1 (mem_primeFactors.mp hu).1).mpr hpu
  obtain ⟨k,hk⟩ := chineseRemainderOfFinset f id q.primeFactors hs ht
  obtain ⟨a,ha,haq,e⟩ := small_rep hq k
  exact ⟨a,ha,haq,fun p pp hp => (e.of_dvd hp).trans (hk p (mem_primeFactors.mpr
      ⟨pp,hp,hq.ne'⟩))⟩

lemma mod_compl {q : ℕ} (hq : 0 < q) (x n : ℕ) :
    ∃ b, x+b ≡ n [MOD q] := by
  have h : x ≤ n + x*q := le_trans (Nat.le_mul_of_pos_right x hq) (Nat.le_add_left _ _)
  refine ⟨n + x*q - x, ?_⟩
  rw [Nat.add_sub_of_le h]
  exact (Nat.modEq_iff_dvd' (Nat.le_add_right n (x*q))).mpr (by simp) |>.symm

/-- 只需按奇偶性选择 1 或 2^r 作为第一项的因子。 -/
lemma local_units {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (n : ℕ) :
    ∃ c a b, 0 < c ∧ c ≤ 2^r ∧ Full r c ∧
      a.Coprime q ∧ b.Coprime q ∧ c*a+b ≡ n [MOD q] := by
  let c := if 2 ∣ n then 1 else 2^r
  have hc : 0 < c ∧ c ≤ 2^r ∧ Full r c := by
    unfold c
    split
    · exact ⟨by decide, Nat.pow_pos (by decide), Full.one_right r⟩
    · exact ⟨Nat.pow_pos (by decide), le_rfl, full_pow 2 r⟩
  have h2 : ¬ n ≡ c [MOD 2] := by
    intro e
    have h := e.dvd_iff (dvd_refl 2)
    by_cases hd : 2 ∣ n
    · have he := h.mp hd
      simp [c,hd] at he
    · apply hd
      apply h.mpr
      rw [show c = 2^r by simp [c, hd]]
      exact dvd_pow_self 2 hr.ne'
  have hodd : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬p ∣ c := by
    intro p pp hpc
    unfold c
    split
    · exact pp.not_dvd_one
    · exact fun h => hpc ((prime_dvd_prime_iff_eq pp prime_two).mp (pp.dvd_of_dvd_pow h))
  let f := fun p => if n % p = c % p then 2 else 1
  obtain ⟨a,_,_,ha⟩ := avoid hq f
  obtain ⟨b,hb⟩ := mod_compl hq (c*a) n
  refine ⟨c,a,b,hc.1,hc.2.1,hc.2.2,?_,?_,hb⟩
  · apply Coprime.symm
    refine coprime_of_dvd fun p pp pd hpa => ?_
    have hf := ((ha p pp pd).dvd_iff (dvd_refl p)).mp hpa
    unfold f at hf
    split at hf
    · rename_i he
      have ep := (prime_dvd_prime_iff_eq pp prime_two).mp hf
      subst p
      exact h2 he
    · exact pp.not_dvd_one hf
  · apply Coprime.symm
    refine coprime_of_dvd fun p pp pd hpb => ?_
    have h : n ≡ c*f p [MOD p] := by
      have e := (hb.of_dvd pd).symm.trans
        (((ha p pp pd).mul_left c).add (modEq_zero_iff_dvd.mpr hpb))
      simpa only [add_zero] using e
    unfold f at h
    split at h
    · rename_i he
      have he' : n ≡ c [MOD p] := he
      have e : c ≡ c*2 [MOD p] := he'.symm.trans h
      have hpc : p ≠ 2 := fun h' => h2 (h' ▸ he')
      apply hodd p pp hpc
      have hcc : c+0 ≡ c+c [MOD p] := by simpa only [add_zero, mul_two] using e
      exact modEq_zero_iff_dvd.mp (ModEq.add_left_cancel' c hcc).symm
    · rename_i he
      rw [mul_one] at h
      exact he h

theorem two_full_bound {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (n : ℕ) :
    ∃ x y, 0 < x ∧ 0 < y ∧ x ≤ 2^r*q^(2*r+1) ∧ y ≤ q^(2*r+1) ∧
      Full r x ∧ Full r y ∧ x+y ≡ n [MOD q] := by
  obtain ⟨c,a,b,hc,hcq,hcf,ha,hb,e⟩ := local_units hq hr n
  obtain ⟨u,hu,huq,huf,ea⟩ := unit_full hq ha r
  obtain ⟨v,hv,hvq,hvf,eb⟩ := unit_full hq hb r
  exact ⟨c*u,v,Nat.mul_pos hc hu,hv,Nat.mul_le_mul hcq huq,hvq,
    full_mul hcf huf,hvf,((ea.mul_left c).add eb).trans e⟩
#print axioms two_full_bound
end Erdos1107
