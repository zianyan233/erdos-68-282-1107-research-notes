import RoundSize
import SparseIff

namespace E68.Squares
open E68.Hyper E68.Sparse Filter
noncomputable section
set_option maxHeartbeats 1250000

theorem good {n : ℕ} (hn : 16 ≤ n) (hg : (g n:ℝ) < n.factorial/((n:ℝ)+2)) :
    Close n (lift n) := by
  have he := residue_id (by omega : 2 ≤ n)
  have hh := frac_bound (by omega : 4 ≤ n)
  have hb := (small_cap hn).trans (small_index hn)
  have hp : 0 < (n.factorial:ℝ) := by positivity
  have ht : |n.factorial*(n.factorial*S-lift n)| < n.factorial/((n:ℝ)+2) := by
    rw [abs_lt];constructor <;> linarith [(g_range n).1]
  rw [abs_mul,abs_of_pos hp,←mul_one_div] at ht
  exact lt_of_mul_lt_mul_left ht hp.le

theorem rational_close (h : ∀ᶠ m : ℕ in atTop, ∃ z, Close m z) :
    S ∈ Set.range (Rat.cast : ℚ → ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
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

theorem prevent {q : ℚ} (hq : (q:ℝ) = S) :
    ∀ᶠ n : ℕ in atTop, (g n:ℝ) < cap n + 3 := by
  filter_upwards [eventually_ge_atTop q.den,eventually_ge_atTop 4] with n hd hn
  obtain ⟨t,ht⟩ := Nat.dvd_factorial q.den_pos hd
  apply score_bound hn (z:=(t:ℤ)*q.num)
  rw [ht,←hq,Nat.cast_mul,mul_comm (q.den:ℝ),mul_assoc,E68.Transfer.clear]
  push_cast;rfl

theorem force (hs : Irrational S) :
    ∃ᶠ n : ℕ in atTop, (n.factorial:ℝ)/((n:ℝ)+2) ≤ g n := by
  by_contra ha
  rw [not_frequently] at ha
  apply hs
  apply rational_close
  filter_upwards [ha,eventually_ge_atTop 16] with n hg hn
  exact ⟨lift n,good hn (lt_of_not_ge hg)⟩

theorem erdos68_iff_squares :
    Irrational (∑' n : ℕ, 1 / (((n+2).factorial:ℝ)-1)) ↔
    ∃ᶠ n : ℕ in atTop, cap n + 3 < (g n:ℝ) := by
  change Irrational S ↔ _
  constructor
  · intro hs
    apply ((force hs).and_eventually (eventually_ge_atTop 16)).mono
    rintro n ⟨hg,hn⟩
    exact ((small_cap hn).trans (small_index hn)).trans_le hg
  · intro hh
    rintro ⟨q,hq⟩
    obtain ⟨n,hg,hp⟩ := (hh.and_eventually (prevent hq)).exists
    exact lt_asymm hg hp

theorem erdos68_iff_integer :
    Irrational (∑' n : ℕ, 1 / (((n+2).factorial:ℝ)-1)) ↔
    ∃ᶠ n : ℕ in atTop, (n.factorial:ℤ) ≤ (n+2:ℤ)*g n := by
  change Irrational S ↔ _
  constructor
  · intro hs
    apply (force hs).mono
    intro n hg
    rw [div_le_iff₀ (by positivity),mul_comm] at hg
    exact_mod_cast hg
  · intro hh
    apply erdos68_iff_squares.mpr
    apply (hh.and_eventually (eventually_ge_atTop 16)).mono
    rintro n ⟨hg,hn⟩
    apply ((small_cap hn).trans (small_index hn)).trans_le
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact_mod_cast hg

#print axioms good
#print axioms rational_close
#print axioms erdos68_iff_squares
#print axioms erdos68_iff_integer
end
end E68.Squares
