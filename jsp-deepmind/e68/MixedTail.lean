import MixedScales
import Tail
import Mathlib.Data.Nat.Find

namespace E68.Mixed
open Filter E68.Hyper
set_option maxHeartbeats 900000

private theorem nextPow (t n : ℕ) :
    (t+1)^(n+1) ≤ t^(n+1) + (n+1)*(t+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := Nat.mul_le_mul_right (t+1) ih
    have hu := Nat.pow_le_pow_left (Nat.le_succ t) (n+1)
    rw [pow_succ (t+1) (n+1), pow_succ t (n+1), pow_succ (t+1) n] at *
    nlinarith

def threshold (t : ℕ) := t^(2500*t^58)

private theorem adj {t : ℕ} (ht : 2^100 ≤ t) :
    threshold (t+1) ≤ t^(2600*t^58) := by
  have ht0 : 0 < t := by omega
  have hw : t+1 ≤ 2*t := by omega
  have ha : (t+1)^100 ≤ t^101 := by
    apply (Nat.pow_le_pow_left hw 100).trans
    rw [mul_pow, pow_succ' t 100]
    exact Nat.mul_le_mul_right _ ht
  have hb : 100*(t+1)^58 ≤ 101*t^58 := by
    have hc := Nat.pow_le_pow_left hw 57
    rw [mul_pow] at hc
    have hd := Nat.mul_le_mul_right (t^57) ht
    rw [← pow_succ'] at hd
    have he := nextPow t 57
    rw [show (57:ℕ)+1 = 58 by decide] at hd he
    omega
  unfold threshold
  rw [show 2500*(t+1)^58 = 100*(25*(t+1)^58) by ring, pow_mul]
  apply (Nat.pow_le_pow_left ha _).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right ht0 (by omega)

private theorem under {t : ℕ} (ht : 1 ≤ t) : t ≤ threshold t := by
  have ht0 : 0 < t := ht
  have h : 0 < t^58 := Nat.pow_pos ht0
  exact Nat.le_self_pow (by omega : 2500*t^58 ≠ 0) t

private theorem chooseScale {T M : ℕ} (ht : 2^100 ≤ T) (hm : threshold T ≤ M) :
    ∃ t, 3000 ≤ t ∧ threshold t ≤ M ∧ M ≤ t^(2600*t^58) := by
  let P := fun t => threshold t ≤ M
  have htm : T ≤ M := (under (by omega : 1 ≤ T)).trans hm
  let t := Nat.findGreatest P M
  have hh : T ≤ t := Nat.le_findGreatest (P:=P) htm hm
  have hhi : threshold t ≤ M := Nat.findGreatest_spec (P:=P) htm hm
  have hnext : M < threshold (t+1) := by
    by_contra! h
    have h1 := (under (by omega : 1 ≤ t+1)).trans h
    exact (Nat.findGreatest_is_greatest (P:=P) (show t < t+1 by omega) h1) h
  exact ⟨t, by omega,hhi,hnext.le.trans (adj (ht.trans hh))⟩

/-- 存在既不能整列清，也不能按幂清的项，且其分母带绝对幂次节省。 -/
theorem unconditionalMiss : ∀ᶠ M : ℕ in atTop,
    ∃ n k : ℕ, 2 ≤ n ∧ 1 ≤ k ∧ ¬ d n ∣ M ∧ ¬ n.factorial ^ k ∣ M ∧
      (n.factorial ^ k)^25 ≤ M^24 := by
  filter_upwards [eventually_ge_atTop (threshold (2^100)), eventually_ge_atTop 1] with M hM hM0
  obtain ⟨t,ht,hlo,hhi⟩ := chooseScale (le_refl _) hM
  have h := scaleMiss (show 0 < M by omega) ht hhi
  unfold Cover at h
  push Not at h
  obtain ⟨n,hn,k,hk,hd,hnd⟩ := h
  have hk1 : 1 ≤ k := by
    by_contra! he
    simp [show k=0 by omega] at hnd
  refine ⟨n,k,hn,hk1,hd,hnd,(Nat.pow_le_pow_left hk 25).trans ?_⟩
  apply le_trans _ (Nat.pow_le_pow_left hlo 24)
  unfold threshold
  rw [← pow_mul, ← pow_mul]
  exact le_of_eq (by congr 1; ring)

noncomputable def paid (M : ℕ) (i : ℕ × ℕ) :=
  if d (i.1+2) ∣ M ∨ (i.1+2).factorial ^ (i.2+1) ∣ M then base i else (0:ℝ)

theorem paidRange (M : ℕ) (i : ℕ × ℕ) : 0 ≤ paid M i ∧ paid M i ≤ base i := by
  have hh : 0 ≤ base i := baseNonneg i
  unfold paid
  split <;> simp [hh]

theorem sumPaid (M : ℕ) : Summable (paid M) :=
  baseSummable.of_nonneg_of_le (fun i => (paidRange M i).1) (fun i => (paidRange M i).2)

theorem mixedTail : ∀ᶠ M : ℕ in atTop,
    (M:ℝ) ≤ ((M:ℝ) * (S - ∑' i, paid M i))^25 := by
  filter_upwards [unconditionalMiss, eventually_ge_atTop 1] with M h hM
  obtain ⟨n,k,hn,hk,hd,hnd,hb⟩ := h
  let i := (n-2,k-1)
  have hn' : i.1+2=n := Nat.sub_add_cancel hn
  have hk' : i.2+1=k := Nat.sub_add_cancel hk
  have hh : 1 / ((n.factorial:ℝ)^k) ≤ S - ∑' i, paid M i := by
    have hh := (baseSummable.sub (sumPaid M)).le_tsum i
      (fun j _ => sub_nonneg.mpr (paidRange M j).2)
    rw [Summable.tsum_sub baseSummable (sumPaid M), total] at hh
    simpa only [paid, hn', hk', hd, hnd, or_self, ite_false, sub_zero, base] using hh
  have hp : 0 < (n.factorial:ℝ)^k := by positivity
  have hm : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  apply le_trans _ (pow_le_pow_left₀ (by positivity : 0 ≤ (M:ℝ) * (1 / (n.factorial:ℝ)^k))
    (mul_le_mul_of_nonneg_left hh hm.le) 25)
  rw [← mul_div_assoc, mul_one, div_pow, le_div_iff₀ (by positivity), pow_succ' (M:ℝ) 24]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hb) hm.le

#print axioms unconditionalMiss
#print axioms mixedTail
end E68.Mixed
