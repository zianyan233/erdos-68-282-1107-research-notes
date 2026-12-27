import Raise
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! AI：同一进程避开每个奇素数的两个剩余类。 -/
namespace Erdos1107.Small
open Nat Finset
open scoped Classical

lemma one_class (N a : ℕ) {q : ℕ} (hq : 0 < q) :
    |((#((range N).filter fun i => i ≡ a [MOD q]) : ℕ) : ℚ) - N / (q:ℚ)| ≤ 1 := by
  let S := (range N).filter fun i => i ≡ a [MOD q]
  have u : S.card ≤ N/q+1 := by
    rw [← card_range (N/q+1)]
    apply card_le_card_of_injOn (fun i => i / q)
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (mem_range.mp (mem_filter.mp hi).1).le))
    · intro i hi j hj h
      have h' : i%q = j%q := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      change i/q=j/q at h
      have a1 := Nat.div_add_mod i q
      rw [h,h'] at a1
      exact a1.symm.trans (Nat.div_add_mod j q)
  have l : N/q ≤ S.card := by
    rw [← card_range (N/q)]
    apply card_le_card_of_injOn (fun i => a%q + q*i)
    · intro i hi
      refine mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩
      · have he := (Nat.le_div_iff_mul_le hq).mp
          (show i+1≤N/q from mem_range.mp hi)
        rw [Nat.add_mul,one_mul,Nat.mul_comm i] at he
        have := Nat.mod_lt a hq
        change a%q+q*i<N
        omega
      · simpa only [add_zero] using (mod_modEq a q).add
          (modEq_zero_iff_dvd.mpr (dvd_mul_right q i))
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel h)
  have e := Nat.div_add_mod N q
  have he : (q:ℚ)*((N/q:ℕ):ℚ) + ((N%q:ℕ):ℚ) = N := by exact_mod_cast e
  have hq' : (0:ℚ)<q := by exact_mod_cast hq
  have hlt : ((N%q:ℕ):ℚ)<q := by exact_mod_cast Nat.mod_lt N hq
  have u' : (S.card:ℚ) ≤ ((N/q:ℕ):ℚ)+1 := by exact_mod_cast u
  have l' : ((N/q:ℕ):ℚ) ≤ S.card := by exact_mod_cast l
  have nr : (0:ℚ) ≤ ((N%q:ℕ):ℚ) := by positivity
  change |(S.card:ℚ)-N/(q:ℚ)|≤1
  rw [abs_le]
  constructor
  · rw [le_sub_comm, div_le_iff₀ hq']
    nlinarith
  · rw [sub_le_comm, le_div_iff₀ hq']
    nlinarith

noncomputable def box (s : Finset ℕ) (N q a : ℕ) : Finset ℕ :=
  (range N).filter fun i => i ≡ a [MOD q] ∧
    ∀ p ∈ s, ¬ p ∣ 3*i+1 ∧ ¬ p ∣ 3*i+2

lemma bad_class {p q : ℕ} (hp : p.Prime) (hp5 : 5≤p) (hc : q.Coprime p) (a b : ℕ) :
    ∃ u : ℕ, ∀ i : ℕ, i ≡ u [MOD q*p] ↔ i ≡ a [MOD q] ∧ p ∣ 3*i+b := by
  have h3 : (3:ℕ).Coprime p :=
    (Nat.coprime_primes (by decide : Nat.Prime 3) hp).mpr (by omega)
  obtain ⟨w,hw,hw'⟩ := chineseRemainder h3 0 1
  obtain ⟨v,rfl⟩ := modEq_zero_iff_dvd.mp hw
  obtain ⟨z,hz⟩ := mod_compl hp.pos b 0
  obtain ⟨u,ha,hu⟩ := chineseRemainder hc a (v*z)
  have he : 3*u+b ≡ 0 [MOD p] := by
    have h' := (hu.mul_left 3).trans
      (by simpa [mul_assoc] using hw'.mul_right z : 3*(v*z) ≡ z [MOD p])
    rw [add_comm]
    exact (h'.add_left b).trans hz
  refine ⟨u,?_⟩
  intro i
  rw [← modEq_and_modEq_iff_modEq_mul hc]
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨h1.trans ha, modEq_zero_iff_dvd.mp (((h2.mul_left 3).add_right b).trans he)⟩
  · rintro ⟨h1,h2⟩
    have hi : 3*i ≡ 3*u [MOD p] :=
      ModEq.add_right_cancel' b ((modEq_zero_iff_dvd.mpr h2).trans he.symm)
    have hh (x : ℕ) : v*(3*x) ≡ x [MOD p] := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hw'.mul_right x
    exact ⟨h1.trans ha.symm, (hh i).symm.trans ((hi.mul_left v).trans (hh u))⟩

lemma split_box {p q : ℕ} (hp : p.Prime) (hp5 : 5≤p) (hc : q.Coprime p)
    (s : Finset ℕ) (N a : ℕ) :
    ∃ u v : ℕ, (box s N q a).card = (box (insert p s) N q a).card +
      (box s N (q*p) u).card + (box s N (q*p) v).card := by
  obtain ⟨u,hu⟩ := bad_class hp hp5 hc a 1
  obtain ⟨v,hv⟩ := bad_class hp hp5 hc a 2
  refine ⟨u,v,?_⟩
  have ex (w : Finset ℕ) : w.card = ∑ _ ∈ w, (1:ℕ) := by simp
  rw [ex,ex (box (insert p s) N q a),ex (box s N (q*p) u),ex (box s N (q*p) v)]
  simp only [box,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hne : ¬(p ∣ 3*i+1 ∧ p ∣ 3*i+2) := by
    rintro ⟨ha,hb⟩
    have hh := Nat.dvd_sub hb ha
    rw [show 3*i+2-(3*i+1)=1 by omega] at hh
    exact hp.not_dvd_one hh
  by_cases h : i ≡ a [MOD q] <;> by_cases h' : p ∣ 3*i+1 <;>
    by_cases h'' : p ∣ 3*i+2 <;>
    first | exact False.elim (hne ⟨h',h''⟩)
          | simp [hu i, hv i,h,h',h'']

#print axioms one_class
#print axioms bad_class
#print axioms split_box
end Erdos1107.Small
