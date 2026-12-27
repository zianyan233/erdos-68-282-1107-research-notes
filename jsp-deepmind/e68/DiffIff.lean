import DiffWindow
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace E68.Differences
open E68.Hyper Filter
noncomputable section
set_option maxHeartbeats 700000

def Safe (m : ℕ) := ∀ j : ℕ, 2^j ≤ 2*jump m →
    ∃ w : ℤ, |P m (2^j) - (w:ℝ)| ≤ 1/8

theorem unique_round {x : ℝ} {z w : ℤ} (hz : |x-z| < (2:ℝ)/5) (hw : |x-w| < 1/5) :
    z = w := by
  have hp : |(z:ℝ)-w| < 1 := by
    rw [abs_lt] at hz hw ⊢
    constructor <;> linarith
  have h₁ : (-1:ℤ) < z - w := by exact_mod_cast (abs_lt.mp hp).1
  have h₂ : z - w < 1 := by exact_mod_cast (abs_lt.mp hp).2
  omega

theorem near {m : ℕ} (hm : 65536 ≤ m) (hs : Safe m) {j : ℕ} (hj : 2^j ≤ 2*jump m) :
    ∃ z : ℤ, |(2:ℝ)^j * ((W m:ℝ)*S) - z| < 1/5 := by
  obtain ⟨z,h0,hz⟩ := window hm (by exact Nat.one_le_pow _ _ (by decide)) hj
  obtain ⟨v,hv⟩ := hs j hj
  have hb : (11:ℝ)/((m:ℝ)+1) < 1/40 := by
    rw [div_lt_iff₀ (by positivity)]; linarith [show (65536:ℝ) ≤ m by exact_mod_cast hm]
  refine ⟨z+v,?_⟩
  rw [abs_le] at hv
  rw [abs_lt, Int.cast_add]
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h0 hz
  constructor <;> linarith

theorem one {m : ℕ} (hm : 65536 ≤ m) (hs : Safe m) :
    ∃ z : ℤ, |(W m:ℝ)*S - z| < 1/5 := by
  have hx : 2^0 ≤ 2*jump m := by have := jump_le m; simp; omega
  simpa using near hm hs hx

theorem double {m : ℕ} (hm : 65536 ≤ m) (hs : Safe m)
    {z : ℤ} (hz : |(W m:ℝ)*S - z| < 1/5)
    {j : ℕ} (hj : 2^j ≤ 2*jump m) :
    (2:ℝ)^j * |(W m:ℝ)*S - z| < 1/5 := by
  induction j with
  | zero => simpa using hz
  | succ j ih =>
    obtain ⟨v,hv⟩ := near hm hs hj
    have hle : 2^j ≤ 2*jump m := (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_succ j)).trans hj
    have he : |(2:ℝ)^j.succ * ((W m:ℝ)*S) - (↑((2:ℤ)^j.succ*z):ℝ)| < 2/5 := by
      push_cast
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^j.succ),pow_succ]
      linarith only [ih hle]
    rw [← unique_round he hv, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, ← mul_sub,
      abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^j.succ)] at hv
    exact hv

theorem lift {m : ℕ} (hm : 65536 ≤ m) (hs : Safe m) {z : ℤ}
    (hz : |(W m:ℝ)*S - z| < 1/5) :
    (jump m:ℝ) * |(W m:ℝ)*S - z| < 1/5 := by
  let t := Nat.log 2 (jump m)
  have ha : jump m < 2^(t+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have hb : 2^(t+1) ≤ 2*jump m := by
    rw [_root_.pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by have := jump_le m; omega : jump m ≠ 0))
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (show (jump m:ℝ) ≤ 2^(t+1) by exact_mod_cast ha.le) (abs_nonneg _)) (double hm hs hz hb)

theorem ofSafe (hs : ∀ᶠ m : ℕ in atTop, Safe m) : ∃ q : ℚ, (q:ℝ) = S := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hs.and (eventually_ge_atTop 65536))
  obtain ⟨z,hz⟩ := one (hN N le_rfl).2 (hN N le_rfl).1
  have hg : ∀ m ≥ N, ∃ w : ℤ, |(W m:ℝ)*S - w| < 1/5 ∧
      |(W N:ℝ)*S - z| ≤ |(W m:ℝ)*S - w| := by
    intro m hu
    induction m, hu using Nat.le_induction with
    | base => exact ⟨z,hz,le_rfl⟩
    | succ m hm ih =>
      obtain ⟨v,hv,hv'⟩ := ih
      have he := lift (hN m hm).2 (hN m hm).1 hv
      refine ⟨(jump m:ℤ)*v,?_⟩
      have hp : (1:ℝ) ≤ jump m := by exact_mod_cast (le_trans (by omega : 1 ≤ m+1) (jump_le m))
      rw [W_next, Nat.cast_mul, mul_comm (W m:ℝ), Int.cast_mul, Int.cast_natCast,
        mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg (jump m))]
      exact ⟨he,hv'.trans (le_mul_of_one_le_left (abs_nonneg _) hp)⟩
  have hval : (W N:ℝ)*S = z := by
    by_contra hn
    have hp := abs_pos.mpr (sub_ne_zero.mpr hn)
    obtain ⟨t,ht⟩ := exists_nat_gt (1 / |(W N:ℝ)*S - z|)
    let m := N+t
    have hm : N ≤ m := by unfold m; omega
    have ht' : (t:ℝ) ≤ jump m := by
      exact_mod_cast (le_trans (by unfold m; omega : t ≤ m+1) (jump_le m))
    obtain ⟨v,hv,hv'⟩ := hg m hm
    have hlt := lift (hN m hm).2 (hN m hm).1 hv
    have hc := mul_le_mul ht' hv' hp.le (Nat.cast_nonneg (jump m))
    linarith only [hlt,hc,(div_lt_iff₀ hp).mp ht]
  refine ⟨(z:ℚ) / W N, ?_⟩
  have hp : 0 < (W N:ℝ) := by exact_mod_cast Wpos N
  push_cast
  rw [div_eq_iff hp.ne', mul_comm]
  exact hval.symm

theorem safeOfRat (q : ℚ) (hq : (q:ℝ) = S) : ∀ᶠ m : ℕ in atTop, Safe m := by
  filter_upwards [eventually_ge_atTop q.den, eventually_ge_atTop 65536] with m hmd hm
  intro j hj
  obtain ⟨z,h0,hz⟩ := window hm (by exact Nat.one_le_pow _ _ (by decide)) hj
  have hd : q.den ∣ 2^j*W m := dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (Nat.dvd_factorial q.den_pos hmd) _) _
  obtain ⟨t,ht⟩ := hd
  let w : ℤ := t*q.num
  have he : (↑(2^j*W m:ℕ):ℝ)*S = w := by
    rw [ht,← hq,Rat.cast_def]
    unfold w
    have hp : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
    push_cast
    field_simp
  rw [he] at h0 hz
  have hb : (11:ℝ)/((m:ℝ)+1) < 1/8 := by
    rw [div_lt_iff₀ (by positivity)]; linarith [show (65536:ℝ) ≤ m by exact_mod_cast hm]
  refine ⟨w-z,?_⟩
  rw [Int.cast_sub,abs_le]
  constructor <;> linarith

theorem erdos68_iff_diff :
    Irrational (∑' n : ℕ, 1 / ((n+2).factorial - 1 : ℝ)) ↔
    ∃ᶠ m : ℕ in atTop, ¬ Safe m := by
  change Irrational S ↔ ∃ᶠ m : ℕ in atTop, ¬ Safe m
  simp only [Filter.Frequently,not_not]
  constructor
  · exact fun hi hs => hi (ofSafe hs)
  · rintro h ⟨q,hq⟩
    exact h (safeOfRat q hq)
end
#print axioms ofSafe
#print axioms safeOfRat
#print axioms erdos68_iff_diff
end E68.Differences
