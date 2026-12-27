import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import FormalConjecturesForMathlib.Data.Nat.Full

/-! 二前缀 **既约** 分母的有限下界。并不声称已证无理性。 -/
namespace E68
open Nat

theorem commonPart {a b c : ℕ} (h : a ∣ c * b) : a ∣ c * gcd a b := by
  rw [← Nat.gcd_mul_left]
  exact Nat.dvd_gcd (Nat.dvd_mul_left _ _) h

theorem addLoss (x y : ℚ) :
    x.den * y.den ∣ (x+y).den * gcd x.den y.den ^ 2 := by
  have hx : x.den ∣ (x+y).den * y.den := by
    simpa only [add_sub_cancel_right] using Rat.sub_den_dvd (x+y) y
  have hy : y.den ∣ (x+y).den * x.den := by
    simpa only [add_sub_cancel_left] using Rat.sub_den_dvd (x+y) x
  have hy' := commonPart hy
  rw [Nat.gcd_comm y.den] at hy'
  have hl := Nat.lcm_dvd (commonPart hx) hy'
  rw [← Nat.gcd_mul_lcm x.den y.den]
  convert Nat.mul_dvd_mul_left (gcd x.den y.den) hl using 1; ring

theorem gcdProd (a b c : ℕ) :
    gcd (a*b) c ∣ gcd a c * gcd b c := by
  let t := gcd (a*b) c
  have hc : t ∣ c := Nat.gcd_dvd_right _ _
  have hab : t ∣ a*b := Nat.gcd_dvd_left _ _
  have hag : t ∣ a * gcd b c := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd hab (hc.trans (Nat.dvd_mul_left _ _))
  rw [← Nat.gcd_mul_right]
  exact Nat.dvd_gcd hag (hc.trans (Nat.dvd_mul_right _ _))

def d (n : ℕ) : ℕ := n.factorial - 1
def term (n : ℕ) : ℚ := 1 / (d n : ℚ)
def block (a : ℕ) : ℕ → ℚ
  | 0 => 0
  | k+1 => block a k + term (a+k+1)
def P (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => P a k * d (a+k+1)
def loss (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => loss a k * gcd (P a k) (d (a+k+1)) ^ 2

theorem dpos {n : ℕ} (hn : 2 ≤ n) : 0 < d n := by
  have h := Nat.factorial_le hn
  change 2 ≤ n.factorial at h
  unfold d
  omega

theorem denTerm {n : ℕ} (hn : 2 ≤ n) : (term n).den = d n := by
  have hp := dpos hn
  simp [term, Rat.den_inv, Nat.ne_of_gt hp]

theorem denBlock (a k : ℕ) (ha : 1 ≤ a) : (block a k).den ∣ P a k := by
  induction k with
  | zero => simp [block, P]
  | succ k ih =>
    rw [block, P]
    have h := Rat.add_den_dvd (block a k) (term (a+k+1))
    rw [denTerm (by omega : 2 ≤ a+k+1)] at h
    exact h.trans (Nat.mul_dvd_mul_right ih _)

theorem blockLoss (a k : ℕ) (ha : 1 ≤ a) : P a k ∣ (block a k).den * loss a k := by
  induction k with
  | zero => exact Nat.one_dvd _
  | succ k ih =>
    rw [P, block, loss]
    have h := addLoss (block a k) (term (a+k+1))
    rw [denTerm (by omega : 2 ≤ a+k+1)] at h
    have hg := Nat.gcd_dvd_gcd_of_dvd_left (d (a+k+1)) (denBlock a k ha)
    have hh := h.trans (Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hg 2))
    have hl := Nat.mul_dvd_mul_right ih (d (a+k+1))
    rw [Nat.mul_right_comm _ (loss a k)] at hl
    refine hl.trans ?_
    convert Nat.mul_dvd_mul_right hh (loss a k) using 1; ring

theorem gapGcd {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    gcd (d i) (d j) ≤ j ^ (j-i) := by
  let r := (i+1).ascFactorial (j-i)
  have he : i.factorial * r = j.factorial := by
    unfold r
    rw [Nat.factorial_mul_ascFactorial, Nat.add_sub_of_le hij.le]
  have hr : 1 < r := by
    have hl := (Nat.factorial_lt hi).mpr hij
    by_contra! hh
    have hle := Nat.mul_le_mul_left i.factorial hh
    rw [he, mul_one] at hle
    omega
  have hd : d j - d i * r = r - 1 := by
    unfold d
    rw [Nat.sub_mul, one_mul, he]
    have hp : r ≤ j.factorial := by
      rw [← he]
      exact Nat.le_mul_of_pos_left r (Nat.factorial_pos _)
    omega
  have ht := Nat.dvd_sub (Nat.gcd_dvd_right (d i) (d j))
    ((Nat.gcd_dvd_left (d i) (d j)).trans (Nat.dvd_mul_right _ r))
  rw [hd] at ht
  have ht' := Nat.le_of_dvd (by omega : 0 < r-1) ht
  have hpow := Nat.ascFactorial_le_pow_add i (j-i)
  rw [Nat.add_sub_of_le hij.le] at hpow
  exact ht'.trans ((Nat.sub_le r 1).trans hpow)

def dist (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => dist a b k + (b-(a+k+1))*2

theorem distFormula (a b k : ℕ) (hk : a+k ≤ b) :
    dist a b k + k*(k+1) = 2*k*(b-a) := by
  induction k with
  | zero => simp [dist]
  | succ k ih =>
    have h := ih (by omega)
    have he : b-a = b-(a+k+1)+(k+1) := by omega
    rw [dist]
    rw [he] at h ⊢
    nlinarith

theorem lastLoss (a b k : ℕ) (ha : 1 ≤ a) (hk : a+k < b) :
    gcd (P a k) (d b) ^ 2 ≤ b ^ (dist a b k) := by
  induction k with
  | zero => simp [P, dist]
  | succ k ih =>
    rw [P, dist, pow_add]
    have h := gcdProd (P a k) (d (a+k+1)) (d b)
    have hp : 0 < d b := dpos (by omega)
    have hh := Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right _ hp)
      (Nat.gcd_pos_of_pos_right _ hp)) h
    apply (Nat.pow_le_pow_left hh 2).trans
    rw [mul_pow, Nat.pow_mul]
    exact Nat.mul_le_mul (ih (by omega)) (Nat.pow_le_pow_left (gapGcd (by omega) hk) 2)

def E : ℕ → ℕ
  | 0 => 0
  | k+1 => E k + k*(k+1)

theorem cubic (k : ℕ) : 3 * E k + k = k ^ 3 := by
  induction k with
  | zero => simp [E]
  | succ k ih =>
    rw [E]
    nlinarith

theorem lossLe (a k : ℕ) (ha : 1 ≤ a) : loss a k ≤ (a+k) ^ E k := by
  induction k with
  | zero => simp [loss, E]
  | succ k ih =>
    have h := distFormula a (a+k+1) k (by omega)
    rw [show a+k+1-a = k+1 by omega] at h
    have he : dist a (a+k+1) k = k*(k+1) := by nlinarith
    have ht := lastLoss a (a+k+1) k ha (by omega)
    rw [he] at ht
    rw [loss, E, pow_add]
    exact Nat.mul_le_mul (ih.trans (Nat.pow_le_pow_left (by omega) _)) ht

theorem lowP (a k : ℕ) : d (a+1) ^ k ≤ P a k := by
  induction k with
  | zero => simp [P]
  | succ k ih =>
    rw [P, pow_succ]
    exact Nat.mul_le_mul ih (Nat.sub_le_sub_right (Nat.factorial_le (by omega)) _)

def H (n : ℕ) : ℚ := block 1 (n-1)

theorem prefixDiff (a k : ℕ) (ha : 1 ≤ a) : H (a+k) - H a = block a k := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    have he : H (a+k+1) = H (a+k) + term (a+k+1) := by
      unfold H
      rw [show a+k+1-1 = (a+k-1)+1 by omega, block,
        show 1+(a+k-1)+1 = a+k+1 by omega]
    rw [show a+k.succ = a+k+1 by omega, he, block, ← ih]
    ring

theorem lossPos (a k : ℕ) (ha : 1 ≤ a) : 0 < loss a k := by
  induction k with
  | zero => simp [loss]
  | succ k ih =>
    rw [loss]
    exact Nat.mul_pos ih (Nat.pow_pos (Nat.gcd_pos_of_pos_right _ (dpos (by omega))))

theorem twoPrefixes (a k : ℕ) (ha : 1 ≤ a) :
    d (a+1) ^ k ≤ (H (a+k)).den * (H a).den * (a+k) ^ E k := by
  have h := Rat.sub_den_dvd (H (a+k)) (H a)
  rw [prefixDiff a k ha] at h
  exact (lowP a k).trans ((Nat.le_of_dvd
    (Nat.mul_pos (Rat.den_pos _) (lossPos a k ha))
    (blockLoss a k ha)).trans (Nat.mul_le_mul
      (Nat.le_of_dvd (Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)) h) (lossLe a k ha)))

#print axioms blockLoss
#print axioms cubic
#print axioms twoPrefixes
end E68
