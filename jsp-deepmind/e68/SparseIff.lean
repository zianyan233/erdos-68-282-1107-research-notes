import SparseError
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace E68.Sparse
open E68.Hyper Filter
noncomputable section
set_option maxHeartbeats 900000

def Close (m : ℕ) (z : ℤ) : Prop := |(m.factorial:ℝ)*S - z| < 1/((m:ℝ)+2)

theorem locate (m : ℕ) (hm : 1 ≤ m) (hin : Inside m) :
    ∃ z : ℤ, Close m z := by
  obtain ⟨b,hb,z,hz⟩ := (inside _).mp hin
  refine ⟨z, ?_⟩
  have he := error m hm
  have hb' : (b:ℝ) ≤ m := by exact_mod_cast hb
  have hz' : (F m:ℝ) + b = (K m:ℝ) * z := by exact_mod_cast hz
  have hh : (K m:ℝ) * |(m.factorial:ℝ)*S - z| < (m:ℝ)+1 := by
    rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (K m)), ← abs_mul, mul_sub, ←mul_assoc,
        ← Nat.cast_mul, ←largeEq, ←hz', abs_lt]
    constructor <;> linarith [he.1, he.2, Nat.cast_nonneg (α:=ℝ) b]
  unfold Close
  rw [Int.cast_natCast, lt_div_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ m+1)
  simp only [K, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hh
  nlinarith

theorem consecutive {m : ℕ} {z w : ℤ} (h : Close m z) (h' : Close (m+1) w) :
    w = ((m:ℤ)+1)*z := by
  unfold Close at h h'
  have h1 : |((m:ℝ)+1)*((m.factorial:ℝ)*S - z)| < ((m:ℝ)+1)/(m+2) := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < m+1)]
    simpa [div_eq_mul_inv] using mul_lt_mul_of_pos_left h (by positivity : (0:ℝ) < (m:ℝ)+1)
  have h2 : |((m+1).factorial:ℝ)*S - w| < 1/((m:ℝ)+2) :=
    h'.trans (one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith))
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,Nat.cast_one] at h2
  have hsum : ((m:ℝ)+1)/(m+2) + 1/(m+2) = 1 := by
    rw [← add_div]
    field_simp
    ring
  have hl : |(w:ℝ) - (m+1:ℝ)*z| < 1 := by
    rw [abs_lt] at h1 h2 ⊢
    constructor <;> linarith
  have hlo : (-1:ℤ) < w - (m+1:ℤ)*z := by exact_mod_cast (abs_lt.mp hl).1
  have hhi : w - (m+1:ℤ)*z < 1 := by exact_mod_cast (abs_lt.mp hl).2
  omega

theorem rationalOfInside (h : ∀ᶠ m : ℕ in atTop, Inside m) :
    S ∈ Set.range (Rat.cast : ℚ → ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (show ∀ᶠ m : ℕ in atTop, ∃ z, Close m z from by
      filter_upwards [h,eventually_ge_atTop 1] with m hm hm1
      exact locate m hm1 hm)
  obtain ⟨z,hz⟩ := hN N le_rfl
  have prop : ∀ m ≥ N, ∃ w : ℤ, Close m w ∧
      |(N.factorial:ℝ)*S - z| ≤ |(m.factorial:ℝ)*S - w| := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨z,hz,le_rfl⟩
    | succ m hm ih =>
      obtain ⟨v,hv,hvl⟩ := ih
      obtain ⟨w,hw⟩ := hN (m+1) (by omega)
      refine ⟨w,hw,hvl.trans ?_⟩
      rw [consecutive hv hw, Nat.factorial_succ]
      push_cast
      rw [mul_assoc, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0:ℝ) < m+1)]
      exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Nat.cast_nonneg (α:=ℝ) m])
  have he : (N.factorial:ℝ)*S = z := by
    by_contra hn
    have hp := abs_pos.mpr (sub_ne_zero.mpr hn)
    obtain ⟨n, nlarge⟩ := exists_nat_gt (1 / |(N.factorial:ℝ)*S - z|)
    obtain ⟨w,hw,hwl⟩ := prop (N+n) (by omega)
    have hle : (1:ℝ) / |(N.factorial:ℝ)*S - z| < ((N+n:ℕ):ℝ) + 2 := by
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) N]
    have hl := (div_lt_iff₀ hp).mp hle
    have hu := (lt_div_iff₀ (by positivity : (0:ℝ) < ((N+n:ℕ):ℝ)+2)).mp
      (hwl.trans_lt hw)
    linarith
  refine ⟨(z:ℚ) / N.factorial, ?_⟩
  push_cast
  rw [div_eq_iff (by positivity : (N.factorial:ℝ) ≠ 0), mul_comm]
  exact he.symm

theorem insideOfRational (q : ℚ) (hq : (q:ℝ) = S) :
    ∀ᶠ m : ℕ in atTop, Inside m := by
  filter_upwards [eventually_ge_atTop q.den, eventually_ge_atTop 1] with m hmd hm
  obtain ⟨t,ht⟩ := Nat.dvd_factorial q.den_pos hmd
  let z : ℤ := (t:ℤ) * q.num
  have hqpos : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  have he : (large m:ℝ)*S = (K m:ℝ) * z := by
    rw [largeEq,ht,←hq,Rat.cast_def]
    unfold z
    push_cast
    field_simp
  have hr := error m hm
  rw [he] at hr
  have ha : (F m:ℤ) ≤ (K m:ℤ)*z := by exact_mod_cast hr.1
  have hb : (K m:ℤ)*z < (F m:ℤ)+m+1 := by exact_mod_cast hr.2
  let b := ((K m:ℤ)*z - F m).toNat
  have hb' : b ≤ m := by unfold b; omega
  have hz : (F m:ℤ)+b = (K m:ℤ)*z := by unfold b; omega
  refine (inside m).mpr ⟨b,hb',?_⟩
  have hd : (K m:ℤ) ∣ (F m:ℤ)+b := ⟨z,hz⟩
  exact_mod_cast hd

/-- 原实数目标等价于一个只含自然数的稀疏分列模窗不断失效。 -/
theorem erdos68_iff_sparse :
    Irrational (∑' n : ℕ, 1 / ((n+2).factorial - 1 : ℝ)) ↔
    ∃ᶠ m : ℕ in atTop, ¬ Inside m := by
  change Irrational S ↔ ∃ᶠ m : ℕ in atTop, ¬ Inside m
  simp only [Filter.Frequently,not_not]
  constructor
  · exact fun hi h => hi (rationalOfInside h)
  · rintro h ⟨q,hq⟩
    exact h (insideOfRational q hq)

#print axioms rationalOfInside
#print axioms insideOfRational
#print axioms erdos68_iff_sparse
end
end E68.Sparse
