import DiffBasis
import Mathlib.Analysis.Complex.ExponentialBounds

namespace E68.Differences
open Nat
noncomputable section
set_option maxHeartbeats 850000

def order (m : ℕ) : ℕ := 256 * Nat.log 2 m
def depth (m : ℕ) : ℕ := 3*m/5

theorem stat {m : ℕ} (hm : 65536 ≤ m) :
    4 ≤ order m ∧ 10*order m ≤ m ∧ Even (order m) ∧
      (m:ℝ)^8 * ((39:ℝ)/40)^(order m) ≤ 1 := by
  let j := Nat.log 2 m
  have hj : 16 ≤ j := Nat.le_log_of_pow_le (by decide) (by simpa using hm)
  have hs : ∀ t : ℕ, 16 ≤ t → 2560*t ≤ 2^t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; omega
  have hpow := hs j hj
  have hlo : 2^j ≤ m := Nat.pow_log_le_self _ (by omega)
  have hhi : m < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  change 4 ≤ 256*j ∧ 10*(256*j) ≤ m ∧ Even (256*j) ∧ _
  refine ⟨by omega, by omega, ⟨128*j,by omega⟩,?_⟩
  have hp : (2:ℝ)^9 * (39/40)^256 ≤ 1 := by norm_num
  have hmp : (m:ℝ)^8 ≤ ((2:ℝ)^9)^j := by
    have h : m^8 ≤ (2^9)^j := by
      rw [← pow_mul]
      apply (Nat.pow_le_pow_left hhi.le 8).trans
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast h
  change (m:ℝ)^8 * ((39:ℝ)/40)^(256*j) ≤ 1
  rw [pow_mul]
  apply le_trans (mul_le_mul_of_nonneg_right hmp (by positivity))
  rw [← mul_pow]
  exact pow_le_one₀ (by positivity) hp

theorem exp43 : Real.exp (4/3) ≤ 39/10 := by
  have hu : Real.exp 1 ≤ 11/4 := by linarith [Real.exp_one_lt_d9]
  have hs : Real.exp (4/3)^3 ≤ ((39:ℝ)/10)^3 := by
    rw [← Real.exp_nat_mul, show ((3:ℕ):ℝ)*(4/3)=((4:ℕ):ℝ)*1 by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hu 4).trans (by norm_num)
  exact le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity : (0:ℝ) ≤ 39/10) hs

theorem ratio {k m h i : ℕ} (hk : k ≤ depth m) (hm : 10*h ≤ m) (hi : m ≤ i+h) :
    (((i:ℝ)+2*h+1) / ((i:ℝ)+1))^k ≤ (39/10:ℝ)^h := by
  have hkn : 3*k ≤ 2*(i+1) := by unfold depth at hk; omega
  have hk' : 3*(k:ℝ) ≤ 2*((i:ℝ)+1) := by exact_mod_cast hkn
  have he : (k:ℝ)*(2*h/((i:ℝ)+1)) ≤ (h:ℝ)*(4/3) := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg (α:=ℝ) h)]
  have hpos : ((i:ℝ)+2*h+1)/((i:ℝ)+1) ≤ Real.exp (2*h/((i:ℝ)+1)) := by
    rw [show ((i:ℝ)+2*h+1)/((i:ℝ)+1)=2*h/((i:ℝ)+1)+1 by field_simp; ring]
    exact Real.add_one_le_exp _
  apply (pow_le_pow_left₀ (by positivity) hpos k).trans
  rw [← Real.exp_nat_mul]
  apply (Real.exp_le_exp.mpr he).trans
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le exp43 _

theorem digit_ratio {k h i M : ℕ} (hk : 1 ≤ k) (hi : h ≤ i)
    (hM : M < B k h (i+1)) : M / B k h i ≤ 2*(i+h+1)^k := by
  have hb := B_positive hk hi
  apply Nat.le_of_lt
  apply (Nat.div_lt_iff_lt_mul hb).mpr
  have hu := hM.trans_le (B_le k h (i+1))
  rw [show i+1+h=i+h+1 by omega, factorial_succ, mul_pow] at hu
  apply lt_of_lt_of_le hu
  rw [show 2*(i+h+1)^k*B k h i = (i+h+1)^k*(2*B k h i) by ring]
  exact Nat.mul_le_mul_left _ (B_low hk hi)

theorem one_digit {k m i h c : ℕ} (hk : 1 ≤ k) (hkm : k ≤ depth m)
    (hm : 10*h ≤ m) (hi : m ≤ i) (hh : 4 ≤ h) (hc : c ≤ 2*(i+h+1)^k) :
    (c:ℝ)*Δ h (r k) i ≤ 4*h*(39/40:ℝ)^h := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (by omega : h ≤ i)
  rw [add_comm h a] at hi hc ⊢
  have hd := central hk hh a
  have hp := ratio hkm hm hi
  have hc' : (c:ℝ) ≤ 2*((a:ℝ)+2*h+1)^k := by
    rw [show (a:ℝ)+2*h+1= ↑(a+h+h+1:ℕ) by push_cast; ring]
    exact_mod_cast hc
  apply le_trans (mul_le_mul_of_nonneg_right hc' (r_posdif hk _ _).le)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4^h by positivity)
  rw [show (4:ℝ)^h * (2 * ((a:ℝ)+2*h+1)^k * Δ h (r k) (a+h)) =
      2*((a:ℝ)+2*h+1)^k * (4^h * Δ h (r k) (a+h)) by ring]
  apply le_trans (mul_le_mul_of_nonneg_left hd (by positivity))
  have he := mul_le_mul_of_nonneg_left hp (show 0 ≤ 4*(h:ℝ) by positivity)
  rw [div_pow] at he
  rw [show (4:ℝ)^h * (4*h*(39/40)^h) = 4*h*(39/10)^h by
    rw [← mul_left_comm, ← mul_pow, show (4:ℝ)*(39/40)=39/10 by norm_num]]
  convert he using 1
  ring

end
#print axioms stat
#print axioms one_digit
end E68.Differences
