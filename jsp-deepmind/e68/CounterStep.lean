import Tail
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Find

/- 只检验“固定模数与首阶近似足够”的推理，不改 Erdos68 的目标。 -/
namespace E68.Counter
open Nat
noncomputable section

def cap (n : ℕ) : ℕ := n^2+1
def rad (n p : ℕ) : ℝ := (p:ℝ) * (cap n : ℝ) / (n.factorial:ℝ)^2
def diff (n p j : ℕ) : ℝ :=
  1 / ((n.factorial:ℝ) - 1 - (p:ℝ)*j) - 1 / ((n.factorial:ℝ) - 1)

theorem large {n : ℕ} (hn : 12 ≤ n) : 20*n^5 ≤ n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ]
    apply le_trans _ (Nat.mul_le_mul_left (n+1) ih)
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
    ring_nf
    omega

theorem budget {n p j : ℕ} (hn : 12 ≤ n) (hp : p ≤ n) (hj : j ≤ cap n) :
    2 * cap (n+1) * (1 + p*j) ≤ n.factorial := by
  apply le_trans _ (large hn)
  apply le_trans (Nat.mul_le_mul_left (2*cap (n+1))
    (Nat.add_le_add_left (Nat.mul_le_mul hp hj) 1))
  unfold cap
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  ring_nf
  gcongr <;> omega

theorem room {n p j : ℕ} (hn : 12 ≤ n) (hp : p ≤ n) (hj : j ≤ cap n) :
    0 < (n.factorial:ℝ)-1-(p:ℝ)*j := by
  have h : 2*(1+p*j) ≤ n.factorial := by
    apply le_trans _ (budget hn hp hj)
    exact Nat.mul_le_mul_right _ (by unfold cap; omega)
  have : 2*(1+(p:ℝ)*j) ≤ (n.factorial:ℝ) := by exact_mod_cast h
  linarith [show 0 ≤ (p:ℝ)*j by positivity]

theorem diff_nonneg {n p j : ℕ} (hn : 12 ≤ n) (hp : p ≤ n) (hj : j ≤ cap n) :
    0 ≤ diff n p j := by
  exact sub_nonneg.mpr (one_div_le_one_div_of_le (room hn hp hj)
    (sub_le_self _ (by positivity)))

theorem full {n p : ℕ} (hn : 12 ≤ n) (hp : p ≤ n) :
    rad n p ≤ diff n p (cap n) := by
  have hd := room hn hp (le_refl (cap n))
  have he : 0 < (n.factorial:ℝ)-1 := by
    linarith [show 0 ≤ (p:ℝ)*cap n by positivity]
  unfold rad diff
  rw [show 1 / ((n.factorial:ℝ)-1-(p:ℝ)*cap n) - 1 / ((n.factorial:ℝ)-1) =
     (p:ℝ)*cap n / (((n.factorial:ℝ)-1-(p:ℝ)*cap n) * ((n.factorial:ℝ)-1))
     by field_simp; ring]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  rw [sq]
  exact mul_le_mul (by linarith [show 0 ≤ (p:ℝ)*cap n by positivity])
    (by linarith) he.le (by positivity)

theorem square_aux {a c x : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hx : 2*(c+1)*x ≤ a) :
    c * a^2 ≤ (c+1)*(a-x)^2 := by
  nlinarith only [mul_le_mul_of_nonneg_right hx ha,
    mul_nonneg (show 0 ≤ c+1 by positivity) (sq_nonneg x)]

theorem gap {n p q j : ℕ} (hn : 12 ≤ n) (hp : p ≤ n) (hq : p ≤ q)
    (hj : j < cap n) : diff n p (j+1) - diff n p j ≤ rad (n+1) q := by
  have ha := room hn hp (show j+1 ≤ cap n by omega)
  have hb := room hn hp hj.le
  have hs := budget hn hp (show j+1 ≤ cap n by omega)
  let a := (n.factorial:ℝ)
  let x := 1+(p:ℝ)*(↑(j+1:ℕ):ℝ)
  let c := ((n:ℝ)+1)^2
  have hb' : 0 < a-x := by unfold a x; linarith
  have hc : 2*(c+1)*x ≤ a := by
    unfold c x a
    unfold cap at hs
    exact_mod_cast hs
  have ha' : 0 < a := by unfold a; positivity
  have hd : ((n+1).factorial:ℝ)^2 ≤
      (cap (n+1):ℝ) * ((a-1-(p:ℝ)*↑(j+1:ℕ))*(a-1-(p:ℝ)*j)) := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_pow, Nat.cast_add, Nat.cast_one]
    apply le_trans (square_aux ha'.le (show 0 ≤ c by unfold c; positivity) hc)
    have he : (cap (n+1):ℝ) = c+1 := by simp [cap, c]
    rw [he, sq (a-x)]
    apply mul_le_mul_of_nonneg_left _ (by unfold c; positivity)
    have hj' : (p:ℝ)*j ≤ (p:ℝ)*↑(j+1:ℕ) := by gcongr; omega
    exact mul_le_mul (by unfold x; linarith) (by unfold x; linarith) hb'.le ha.le
  unfold diff rad
  rw [sub_sub_sub_cancel_right]
  rw [show 1 / ((n.factorial:ℝ)-1-(p:ℝ)*↑(j+1:ℕ)) - 1 / ((n.factorial:ℝ)-1-(p:ℝ)*j) =
     (p:ℝ) / ((a-1-(p:ℝ)*↑(j+1:ℕ))*(a-1-(p:ℝ)*j)) by
       unfold a; field_simp; push_cast; ring]
  rw [div_le_div_iff₀ (mul_pos ha hb) (by positivity), mul_assoc]
  exact mul_le_mul (by exact_mod_cast hq) hd (by positivity) (by positivity)

def digit (n p : ℕ) (x : ℝ) : ℕ := Nat.findGreatest (fun j => diff n p j ≤ x) (cap n)

theorem step {n p q : ℕ} (hn : 12 ≤ n) (hp : p ≤ n) (hq : p ≤ q)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ rad n p) :
    0 ≤ x - diff n p (digit n p x) ∧ x - diff n p (digit n p x) ≤ rad (n+1) q := by
  have hu : digit n p x ≤ cap n := Nat.findGreatest_le _
  constructor
  · apply sub_nonneg.mpr
    exact Nat.findGreatest_spec (P:=fun j => diff n p j ≤ x) (Nat.zero_le (cap n)) (by simpa [diff] using hx :
      diff n p 0 ≤ x)
  · rcases hu.eq_or_lt with he|hl
    · rw [he]
      exact le_trans (sub_nonpos.mpr (le_trans hx' (full hn hp)))
        (show 0 ≤ rad (n+1) q by unfold rad; positivity)
    · have hl' := Nat.findGreatest_is_greatest (P:= fun j => diff n p j ≤ x)
        (Nat.lt_succ_self (digit n p x)) hl
      exact le_trans (sub_le_sub (not_le.mp hl').le le_rfl) (gap hn hp hq hl)
end
#print axioms gap
#print axioms step
end E68.Counter
