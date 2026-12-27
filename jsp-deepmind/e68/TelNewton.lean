import Tail
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecificLimits.Normed

namespace E68.Telescope
open Finset Filter
set_option maxHeartbeats 780000

def diff (f : ℕ → ℤ) (n : ℕ) := f (n+1)-f n

def coeff (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => f 0
  | j+1 => coeff (diff f) j

/-- D 个 Newton 系数，即次数 < D -/
def series (b : ℕ → ℤ) (D n : ℕ) : ℤ :=
  ∑ j ∈ range D, b j*(n.choose j:ℤ)

theorem extend (b : ℕ → ℤ) (D n : ℕ) :
    series b (D+1) n = series b D n + b D*(n.choose D:ℤ) := sum_range_succ _ _

theorem next (b : ℕ → ℤ) (D n : ℕ) :
    series b (D+1) (n+1) = series b (D+1) n + series (fun j => b (j+1)) D n := by
  rw [series,series,series,sum_range_succ',sum_range_succ']
  simp only [Nat.choose_succ_succ',Nat.cast_add,mul_add,Nat.choose_zero_right,Nat.cast_one,mul_one,
    sum_add_distrib]
  ring

theorem interpolate (f : ℕ → ℤ) {D n : ℕ} (hn : n < D) : series (coeff f) D n = f n := by
  induction n generalizing f D with
  | zero =>
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
    rw [series,sum_range_succ']
    simp [coeff,Nat.choose_eq_zero_of_lt]
  | succ n ih =>
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
    rw [next,ih f (by omega)]
    change f n + series (coeff (diff f)) d n = _
    rw [ih _ (by omega),diff];ring

theorem coeff_bound {f : ℕ → ℤ} {M : ℤ} (hf : ∀ t, |f t| ≤ M) (j : ℕ) :
    |coeff f j| ≤ M*2^j := by
  induction j generalizing M f with
  | zero => simpa [coeff] using hf 0
  | succ j ih =>
    have hd : ∀ t, |diff f t| ≤ M*2 := by
      intro t
      exact (abs_sub _ _).trans (by linarith only [hf t,hf (t+1)])
    rw [coeff]
    exact (ih hd).trans_eq (by ring)

theorem choose_sub {j D n : ℕ} (hj : j ≤ D) (hn : D ≤ n) :
    (n.choose j:ℤ) ≤ n.choose D * (D.choose j:ℤ) := by
  have h := Nat.choose_mul (n:=n) hj
  rw [← Nat.cast_mul,h]
  exact_mod_cast Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega : D-j ≤ n-j))

theorem size {f : ℕ → ℤ} {M : ℤ} (hf : ∀ t, |f t| ≤ M)
    {D n : ℕ} (hn : D ≤ n) : |series (coeff f) D n| ≤ M*3^D*(n.choose D:ℤ) := by
  have hm : 0 ≤ M := (abs_nonneg _).trans (hf 0)
  rw [series]
  apply le_trans (abs_sum_le_sum_abs _ _)
  have hsum : (∑ j ∈ range (D+1), (2:ℤ)^j*(D.choose j:ℤ)) = 3^D := by
    simpa using (add_pow (2:ℤ) 1 D).symm
  calc
    _ ≤ ∑ j ∈ range D, M*(2^j*(D.choose j:ℤ))*(n.choose D:ℤ) := by
      apply sum_le_sum
      intro j hj
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℤ) (n.choose j))]
      exact (mul_le_mul (coeff_bound hf j) (choose_sub (mem_range.mp hj).le hn)
        (by positivity) (by positivity)).trans_eq (by ring)
    _ ≤ ∑ j ∈ range (D+1), M*(2^j*(D.choose j:ℤ))*(n.choose D:ℤ) := by
      rw [sum_range_succ];exact le_add_of_nonneg_right (by positivity)
    _ = _ := by rw [← sum_mul,← mul_sum,hsum]

#print axioms interpolate
#print axioms size
end E68.Telescope
