import DiffRate
namespace E68.Differences
open Nat Finset

/-- 循序从大到小取余，d 是尚待使用的基的个数。 -/
def rest (k m h : ℕ) : ℕ → ℕ → ℕ
  | 0, M => M
  | d+1, M => rest k m h d (M % B k h (m+d))

noncomputable def toll (h : ℕ) : ℝ := 4*h*(39/40:ℝ)^h

theorem greedy {k m h M d : ℕ} (hk : 1 ≤ k) (hkm : k ≤ depth m)
    (hm : 10*h ≤ m) (hh : 4 ≤ h) (he : Even h) (hM : M < B k h (m+d)) :
    rest k m h d M < B k h m ∧
      ∃ z : ℤ, ∃ e : ℝ, (M:ℝ)*layer k m =
      z + e + (rest k m h d M:ℝ)*layer k m ∧ 0 ≤ e ∧ e ≤ d*toll h := by
  induction d generalizing M with
  | zero =>
    rw [rest]
    exact ⟨by simpa using hM, 0, 0, by simp, le_rfl, by simp⟩
  | succ d ih =>
    let v := B k h (m+d)
    let c := M/v
    let l := M%v
    have hp : 0 < v := B_positive hk (by omega)
    obtain ⟨hl,z,e,hz,h0,h1⟩ := ih (Nat.mod_lt M hp)
    have hr : M < B k h (m+d+1) := by simpa [add_assoc] using hM
    have hc : c ≤ 2*(m+d+h+1)^k := digit_ratio hk (by omega) hr
    obtain ⟨w,hw,hpos⟩ := pos_cut hk (Nat.le_add_right m d) (by omega) he
    have hu := one_digit hk hkm hm (Nat.le_add_right m d) hh hc
    have ha : (M:ℝ) = l + (v:ℝ) * c := by
      exact_mod_cast (Nat.mod_add_div M v).symm
    rw [rest]
    refine ⟨hl,z+(c:ℤ)*w, e+c*Δ h (r k) (m+d), ?_, by positivity, ?_⟩
    · change (M:ℝ)*layer k m = _ + _ + (rest k m h d l:ℝ)*layer k m
      rw [ha, add_mul, mul_comm (v:ℝ), mul_assoc, hw]
      push_cast
      change (l:ℝ)*layer k m = _ at hz
      rw [hz]
      ring
    · rw [Nat.cast_succ, add_mul, one_mul]
      exact add_le_add h1 hu

def scale (m h : ℕ) := (m+h).factorial / m.factorial
def price (k m h : ℕ) :=
  ∑ t ∈ range h, ((m+h).factorial / (m+(t+1)).factorial)^k

noncomputable def endpt (k m h L : ℕ) : ℝ :=
  ((L / m.factorial^k : ℕ):ℝ) * price k m h / ((scale m h:ℝ)^k)

theorem scale_eq (m h : ℕ) : m.factorial * scale m h = (m+h).factorial :=
  Nat.mul_div_cancel' (Nat.factorial_dvd_factorial (Nat.le_add_right m h))

theorem scale_pos (m h : ℕ) : 0 < scale m h := by
  have hp := Nat.factorial_pos (m+h)
  rw [← scale_eq] at hp
  exact Nat.pos_of_mul_pos_left hp

theorem price_eq {k : ℕ} (hk : 1 ≤ k) (m h : ℕ) :
    ((m+h).factorial:ℝ)^k * layer k m = price k m h + r k (m+h) := by
  have hs := (sum_layer hk m).hasSum
  have ht := (hasSum_nat_add_iff' h).mpr hs
  have he : layer k (m+h) =
      layer k m - ∑ i ∈ range h, (1 / ((m+(i+1)).factorial:ℝ)^k) := by
    apply HasSum.tsum_eq
    apply ht.congr_fun
    intro i
    rw [show m+h+(i+1)=m+(i+h+1) by omega]
  rw [r_eq hk, he, mul_sub]
  have hu : (price k m h:ℝ) = ((m+h).factorial:ℝ)^k *
      ∑ i ∈ range h, (1 / ((m+(i+1)).factorial:ℝ)^k) := by
    unfold price
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hd := Nat.factorial_dvd_factorial
      (show m+(i+1) ≤ m+h by have := mem_range.mp hi; omega)
    rw [Nat.cast_pow, Nat.cast_div hd (by positivity), div_pow]
    ring
  rw [hu]
  ring

theorem lower_layer {k : ℕ} (_hk : 1 ≤ k) (i : ℕ) : 0 ≤ layer k i :=
  tsum_nonneg fun _ => by positivity

theorem endpt_eq {k : ℕ} (hk : 1 ≤ k) (m h L : ℕ) :
    (L:ℝ)*layer k m = endpt k m h L +
      ((L%m.factorial^k : ℕ):ℝ)*layer k m +
      ((L/m.factorial^k : ℕ):ℝ)*(m.factorial:ℝ)^k*layer k (m+h) := by
  let p : ℝ := ((L/m.factorial^k : ℕ):ℝ)
  have hl : (L:ℝ) = ((L%m.factorial^k : ℕ):ℝ)+(m.factorial:ℝ)^k*p := by
    unfold p; exact_mod_cast (Nat.mod_add_div _ _).symm
  have hs := price_eq hk m h
  rw [r_eq hk, ← scale_eq, Nat.cast_mul, mul_pow] at hs
  have hp : 0 < (scale m h:ℝ) := by exact_mod_cast scale_pos m h
  have he : (price k m h:ℝ)/(scale m h:ℝ)^k =
      (m.factorial:ℝ)^k * layer k m - (m.factorial:ℝ)^k * layer k (m+h) := by
    rw [div_eq_iff (by positivity)]; linarith only [hs]
  unfold endpt
  rw [mul_div_assoc, he, hl]
  unfold p
  ring

theorem endpt_bound {k m h L : ℕ} (hk : 1 ≤ k) (hL : L < B k h m) :
    0 ≤ (L:ℝ)*layer k m - endpt k m h L ∧
      (L:ℝ)*layer k m - endpt k m h L ≤ 4 * (1/((m:ℝ)+1))^k := by
  have hm := lower_layer hk m
  have hm' := lower_layer hk (m+h)
  have h1 : ((L%m.factorial^k : ℕ):ℝ)*layer k m ≤ 2 * (1/((m:ℝ)+1))^k := by
    apply le_trans _ (r_bound hk m)
    rw [r_eq hk]
    apply mul_le_mul_of_nonneg_right _ hm
    exact_mod_cast (Nat.mod_lt L (by positivity : 0 < m.factorial^k)).le
  have h2 : ((L/m.factorial^k : ℕ):ℝ)*(m.factorial:ℝ)^k*layer k (m+h) ≤
      2 * (1/((m:ℝ)+1))^k := by
    apply le_trans _ ((r_bound hk (m+h)).trans ?_)
    · rw [r_eq hk]
      apply mul_le_mul_of_nonneg_right _ hm'
      exact_mod_cast (Nat.div_mul_le_self L _).trans (hL.le.trans (B_le _ _ _))
    · gcongr
      exact Nat.le_add_right _ _
  rw [endpt_eq hk, add_assoc, add_sub_cancel_left]
  constructor
  · positivity
  · rw [show (4:ℝ) * (1/((m:ℝ)+1))^k =
          2 * (1/((m:ℝ)+1))^k + 2 * (1/((m:ℝ)+1))^k by ring]
    exact add_le_add h1 h2

#print axioms greedy
#print axioms endpt_bound
end E68.Differences
