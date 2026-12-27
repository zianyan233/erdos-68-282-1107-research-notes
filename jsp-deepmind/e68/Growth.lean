import Hyperbola
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! 先合并再约分的双曲截断的真正分母，超过 X 的任意固定次幂。 -/
namespace E68.Hyper
open Nat Finset Filter

def grid (X : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (X+1)) ×ˢ (Finset.range (X+1))).filter
    (fun i => 2 ≤ i.1 ∧ 1 ≤ i.2 ∧ i.1.factorial ^ i.2 ≤ X)

def front (X : ℕ) : ℚ := ∑ i ∈ grid X, atom i

theorem mem_grid {n k X : ℕ} :
    (n,k) ∈ grid X ↔ 2 ≤ n ∧ 1 ≤ k ∧ n.factorial ^ k ≤ X := by
  simp only [grid, mem_filter, mem_product, mem_range, Nat.lt_succ_iff]
  refine ⟨And.right, fun h => ⟨⟨?_,?_⟩,h⟩⟩
  · have ht : n.factorial ≤ n.factorial ^ k := by
      simpa only [pow_one] using Nat.pow_le_pow_right (factorial_pos n) h.2.1
    exact (Nat.self_le_factorial n).trans (ht.trans h.2.2)
  · have hf : 1 < n.factorial := h.1.trans (Nat.self_le_factorial n)
    exact (Nat.le_log_of_pow_le hf h.2.2).trans (Nat.log_le_self _ _)

theorem frontPrime {p X : ℕ} (hp : p.Prime) (hp9 : 9 ≤ p)
    (hx : p.factorial ^ p ≤ X) :
    multiplicity p (front X).den = Nat.log p.factorial X := by
  let _ : Fact p.Prime := ⟨hp⟩
  let K := Nat.log p.factorial X
  have hf : 1 < p.factorial := hp.one_lt.trans_le (Nat.self_le_factorial _)
  have hk : p ≤ K := Nat.le_log_of_pow_le hf hx
  have h0 : X ≠ 0 := (lt_of_lt_of_le (Nat.pow_pos (factorial_pos _)) hx).ne'
  have ht : X < p.factorial ^ (K+1) := Nat.lt_pow_succ_log_self hf X
  have hc : X < (p+1).factorial ^ K := by
    rw [Nat.factorial_succ, mul_pow]
    apply ht.trans_le
    rw [pow_succ', Nat.mul_comm p.factorial]
    have hpp : p.factorial ≤ (p+1)^K :=
      (Nat.factorial_le_pow p).trans ((Nat.pow_le_pow_left (by omega : p ≤ p+1) p).trans
        (Nat.pow_le_pow_right (by omega) hk))
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ hpp
  apply isolated hp9 (by omega : 0 < K) (grid X)
  · exact mem_grid.mpr ⟨hp.two_le, by omega, Nat.pow_log_le_self _ h0⟩
  · rintro ⟨n,k⟩ hi rfl'
    change n=p at rfl'
    subst n
    exact Nat.le_log_of_pow_le hf (mem_grid.mp hi).2.2
  · rintro ⟨n,k⟩ hi _
    exact lt_of_le_of_lt (mem_grid.mp hi).2.2 hc

theorem primeMass (r : ℕ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 9 ≤ p) ∧
      (r : ℝ)/2 ≤ ∑ p ∈ s, (1/(p:ℝ)) := by
  induction r with
  | zero => exact ⟨∅, by simp⟩
  | succ r ih =>
    obtain ⟨s, hs, hr⟩ := ih
    let k := s.sup id + 9
    let t := (4 ^ (#k.primesBelow + 1)).succ.primesBelow \ k.primesBelow
    have ht : ∀ p ∈ t, p.Prime ∧ k ≤ p := by
      intro p hp
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
      have hp' := (Nat.mem_primesBelow.mp ha).2
      exact ⟨hp', Nat.le_of_not_lt (fun hl => hb (Nat.mem_primesBelow.mpr ⟨hl,hp'⟩))⟩
    have hd : Disjoint s t := by
      refine disjoint_left.mpr ?_
      intro p hp hpt
      have hl : p ≤ s.sup id := Finset.le_sup (f:=id) hp
      have hh := (ht p hpt).2
      unfold k at hh
      omega
    refine ⟨s ∪ t, ?_, ?_⟩
    · intro p hp
      rcases mem_union.mp hp with ha|ha
      · exact hs p ha
      · exact ⟨(ht p ha).1, le_trans (by unfold k; omega : 9 ≤ k) (ht p ha).2⟩
    · rw [Finset.sum_union hd, Nat.cast_succ]
      have hh : (1:ℝ)/2 ≤ ∑ p ∈ t, (1/(p:ℝ)) := one_half_le_sum_primes_ge_one_div k
      linarith

theorem logBudget {p X : ℕ} (hp : p.Prime) (hx : p.factorial ^ p ≤ X) :
    (1/(p:ℝ)) * Real.log X ≤ 2 * Real.log (↑(p ^ Nat.log p.factorial X) : ℝ) := by
  let K := Nat.log p.factorial X
  have hf : 1 < p.factorial := hp.one_lt.trans_le (Nat.self_le_factorial _)
  have hk : p ≤ K := Nat.le_log_of_pow_le hf hx
  have hp' := hp.pos
  have hx0 : 0 < X := lt_of_lt_of_le (Nat.pow_pos (factorial_pos _)) hx
  have ht : X ≤ (p^K)^(2*p) := by
    apply (Nat.lt_pow_succ_log_self hf X).le.trans
    apply (Nat.pow_le_pow_left (Nat.factorial_le_pow p) (K+1)).trans
    rw [← Nat.pow_mul, ← Nat.pow_mul]
    apply Nat.pow_le_pow_right hp.pos
    have hk1 : 1 ≤ K := by omega
    nlinarith
  have hlog := Real.log_le_log (by exact_mod_cast hx0 : 0 < (X:ℝ))
    (show (X:ℝ) ≤ ((p^K:ℕ):ℝ) ^ (2*p) by exact_mod_cast ht)
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hlog
  rw [one_div, inv_mul_le_iff₀ (by exact_mod_cast hp' : 0 < (p:ℝ))]
  change Real.log X ≤ (p:ℝ) * (2 * Real.log (↑(p^K:ℕ):ℝ))
  linarith

theorem primeProd {s : Finset ℕ} {D : ℕ} (hd : D ≠ 0)
    (hs : ∀ p ∈ s, p.Prime ∧ 0 < multiplicity p D) :
    (∏ p ∈ s, p ^ multiplicity p D) ∣ D := by
  have ht : s ⊆ D.primeFactors := by
    intro p h
    have pp := (hs p h).1
    have hdv : p ∣ D := Nat.multiplicity_dvd_of_ne_zero (hs p h).2.ne'
    exact Nat.mem_primeFactors.mpr ⟨pp,hdv,hd⟩
  have he : (∏ p ∈ D.primeFactors, p ^ multiplicity p D) = D := by
    calc
      _ = ∏ p ∈ D.primeFactors, p ^ D.factorization p := by
          refine Finset.prod_congr rfl ?_
          intro p hp
          rw [Nat.factorization_def _ (Nat.mem_primeFactors.mp hp).1]
      _ = D := Nat.prod_factorization_pow_eq_self hd
  have hv := Finset.prod_dvd_prod_of_subset s D.primeFactors (fun p => p ^ multiplicity p D) ht
  rw [he] at hv
  exact hv

/-- 超任何固定次幂；结论只谈有理截断，不是原级数的无理性。 -/
theorem superPolynomial (c : ℕ) : ∀ᶠ X : ℕ in atTop, X^c < (front X).den := by
  obtain ⟨s, hs, hr⟩ := primeMass (4*c+1)
  let U : ℕ → ℕ := fun p => p.factorial ^ p
  filter_upwards [eventually_ge_atTop (s.sup U), eventually_ge_atTop 2] with X hX h2
  let D := (front X).den
  have hd : 0 < D := (front X).den_pos
  have he : ∀ p ∈ s, U p ≤ X := fun p h => (Finset.le_sup (f:=U) h).trans hX
  have hh : ∀ p ∈ s, multiplicity p D = Nat.log p.factorial X :=
    fun p h => frontPrime (hs p h).1 (hs p h).2 (he p h)
  have hu : ∀ p ∈ s, p.Prime ∧ 0 < multiplicity p D := by
    intro p h
    have pp := (hs p h).1
    rw [hh p h]
    exact ⟨pp, pp.pos.trans_le (Nat.le_log_of_pow_le
      (pp.one_lt.trans_le (Nat.self_le_factorial p)) (he p h))⟩
  have hpr := primeProd hd.ne' hu
  let f : ℕ → ℕ := fun p => p ^ multiplicity p D
  have hf : ∀ p ∈ s, 0 < f p := fun p h => Nat.pow_pos (hs p h).1.pos
  have hprod : (∏ p ∈ s, (f p:ℝ)) ≤ (D:ℝ) := by exact_mod_cast Nat.le_of_dvd hd hpr
  have hp : ∀ p ∈ s, 0 < (f p:ℝ) := fun p h => by exact_mod_cast hf p h
  have hlog := Real.log_le_log (Finset.prod_pos hp) hprod
  rw [Real.log_prod (fun p h => (hp p h).ne')] at hlog
  have hsum : (∑ p ∈ s, (1/(p:ℝ))) * Real.log X ≤
      2 * (∑ p ∈ s, Real.log (f p:ℝ)) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p h
    unfold f
    rw [hh p h]
    exact logBudget (hs p h).1 (he p h)
  have hXL : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hr' : 2 * (c:ℝ) < ∑ p ∈ s, (1/(p:ℝ)) := by
    push_cast at hr
    linarith
  have hst := mul_lt_mul_of_pos_right hr' hXL
  have hxp : 0 < (X:ℝ) ^ c := by positivity
  have hdp : 0 < (D:ℝ) := by exact_mod_cast hd
  have hfin : (X:ℝ) ^ c < (D:ℝ) := by
    apply (Real.log_lt_log_iff hxp hdp).mp
    rw [Real.log_pow]
    linarith
  exact_mod_cast hfin

#print axioms frontPrime
#print axioms superPolynomial
end E68.Hyper
