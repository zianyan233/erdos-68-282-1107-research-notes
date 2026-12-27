import FiberMiss
import Mathlib.Data.Nat.Find
namespace E68.Fiber
open Filter
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 1050

private theorem nextPow (t n : ℕ) :
    (t+1)^(n+1) ≤ t^(n+1) + (n+1)*(t+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := Nat.mul_le_mul_right (t+1) ih
    have hu := Nat.pow_le_pow_left (Nat.le_succ t) (n+1)
    rw [pow_succ (t+1) (n+1), pow_succ t (n+1), pow_succ (t+1) n] at *
    nlinarith

private theorem adj {t : ℕ} (ht : 2^1000 ≤ t) :
    cut (t+1) ≤ t^(270000*t^200) := by
  have ht0 : 0 < t := by omega
  have hw : t+1 ≤ 2*t := by omega
  have ha : (t+1)^1000 ≤ t^1001 := by
    apply (Nat.pow_le_pow_left hw 1000).trans
    rw [mul_pow, pow_succ' t 1000]
    exact Nat.mul_le_mul_right _ ht
  have hb : 1000*(t+1)^200 ≤ 1001*t^200 := by
    have hc := Nat.pow_le_pow_left hw 199
    rw [mul_pow] at hc
    have hd := Nat.mul_le_mul_right (t^199) ht
    rw [← pow_succ'] at hd
    have he := nextPow t 199
    rw [show (199:ℕ)+1 = 200 by decide] at hd he
    omega

  unfold cut
  apply le_of_pow_le_pow_left₀ (by decide : (1000:ℕ) ≠ 0) (Nat.zero_le _)
  rw [← pow_mul, mul_comm _ 1000, pow_mul]
  apply (Nat.pow_le_pow_left ha _).trans
  rw [← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right ht0 (by omega)

private theorem under {t : ℕ} (ht : 1 ≤ t) : t ≤ cut t := by
  have ht0 : 0 < t := ht
  have h : 0 < t^200 := Nat.pow_pos ht0
  exact Nat.le_self_pow (by omega : 266667*t^200 ≠ 0) t

private theorem chooseScale {T M : ℕ} (ht : 2^1000 ≤ T) (hm : cut T ≤ M) :
    ∃ t, 100000 ≤ t ∧ cut t ≤ M ∧ M ≤ t^(270000*t^200) := by
  let P := fun t => cut t ≤ M
  have htm : T ≤ M := (under (by omega : 1 ≤ T)).trans hm
  let t := Nat.findGreatest P M
  have hh : T ≤ t := Nat.le_findGreatest (P:=P) htm hm
  have hhi : cut t ≤ M := Nat.findGreatest_spec (P:=P) htm hm
  have hnext : M < cut (t+1) := by
    by_contra! h
    have h1 := (under (by omega : 1 ≤ t+1)).trans h
    exact (Nat.findGreatest_is_greatest (P:=P) (show t < t+1 by omega) h1) h
  exact ⟨t, by omega,hhi,hnext.le.trans (adj (ht.trans hh))⟩

theorem missing : ∀ᶠ D : ℕ in atTop,
    ∃ n r : ℕ, 2 ≤ n ∧ 0 < r ∧ ¬ n.factorial ^ r ∣ D ∧
    ((n+r-1).factorial ^ r)^4 ≤ D^3 := by
  filter_upwards [eventually_ge_atTop (cut (2^1000))] with D hD
  obtain ⟨t,ht,hlo,hhi⟩ := chooseScale (le_refl _) hD
  exact miss_at ht hlo hhi

#print axioms missing
end E68.Fiber
