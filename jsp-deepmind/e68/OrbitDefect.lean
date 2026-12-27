import OrbitLift

namespace E68.Orbit
open E68.Quad E68.Differences E68.Stair
set_option maxHeartbeats 1200000

def gap (f : ℤ → ℤ) (x y : ℤ) := f (x+y)-f x-f y

theorem gap_level (n t : ℕ) (x y : ℤ) :
    gap (level n t) x y = gap (credit n t) x y + (d (n+t):ℤ)*gap (paidQ n t) x y := by
  simp only [level,gap];ring

theorem gap_credit {n : ℕ} (hn : 2 ≤ n) (t : ℕ) (x y : ℤ) :
    gap (credit n (t+1)) x y = ((↑(n+t:ℕ):ℤ)+2)*gap (credit n t) x y +
      bonus (n+t)*gap (paidQ n (t+1)) x y := by
  simp only [gap,credit_step hn];ring

theorem gap_quot {n t : ℕ} (hn : 2 ≤ n) {x y : ℤ} (ha : 0 ≤ gap (level n t) x y)
    (hb : gap (level n t) x y ≤ denQ (n+t)) :
    0 ≤ gap (paidQ n (t+1)) x y ∧ gap (paidQ n (t+1)) x y ≤ 2 := by
  have hp := den_pos (by omega : 2 ≤ n+t)
  obtain ⟨h1,h2⟩ := lower_upper hn t x
  obtain ⟨h3,h4⟩ := lower_upper hn t y
  obtain ⟨h5,h6⟩ := lower_upper hn t (x+y)
  have hl : -1 < gap (paidQ n (t+1)) x y := by
    apply lt_of_mul_lt_mul_left _ hp.le
    unfold gap at ha ⊢
    linarith only [ha,h1,h3,h6]
  have hr : gap (paidQ n (t+1)) x y < 3 := by
    apply lt_of_mul_lt_mul_left _ hp.le
    unfold gap at hb ⊢
    linarith only [hb,h2,h4,h5]
  omega

def cap (i : ℕ) : ℤ := ((i:ℤ)-2)*d i

theorem cap_step {i : ℕ} (hi : 5 ≤ i) :
    ((i:ℤ)+2)*cap i + bonus i * 2 ≤ cap (i+1) := by
  have hh : (i:ℤ)*(i+3) ≤ d i := by exact_mod_cast dlarge hi
  unfold cap bonus
  rw [d_next (by omega),Nat.cast_add,Nat.cast_one]
  linarith only [hh]

theorem gap_bound {n : ℕ} (hn : 5 ≤ n) (x y : ℤ) (t : ℕ) :
    (0 ≤ gap (paidQ n t) x y ∧ gap (paidQ n t) x y ≤ 2) ∧
    (0 ≤ gap (credit n t) x y ∧ gap (credit n t) x y ≤ cap (n+t)) := by
  induction t with
  | zero =>
    have he : gap (credit n 0) x y = 0 := by simp [gap,credit,paidQ,walk];ring
    have ht : 0 ≤ cap n := mul_nonneg (by omega) (by positivity)
    rw [he];simp [gap,paidQ,ht]
  | succ t ih =>
    obtain ⟨⟨h1,h2⟩,h3,h4⟩ := ih
    have ha : 0 ≤ gap (level n t) x y := by
      rw [gap_level];exact add_nonneg h3 (mul_nonneg (by positivity) h1)
    have hb : gap (level n t) x y ≤ denQ (n+t) := by
      rw [gap_level]
      apply (add_le_add h4 (mul_le_mul_of_nonneg_left h2
        (Nat.cast_nonneg (α:=ℤ) (d (n+t))))).trans
      unfold cap denQ
      linarith only [Nat.cast_nonneg (α:=ℤ) (d (n+t))]
    obtain ⟨hl,hu⟩ := gap_quot (by omega) ha hb
    have hp : 0 ≤ bonus (n+t) := by unfold bonus;positivity
    rw [gap_credit (by omega),show n+(t+1)=n+t+1 by omega]
    refine ⟨⟨hl,hu⟩,add_nonneg (mul_nonneg (by positivity) h3) (mul_nonneg hp hl),?_⟩
    exact (add_le_add (mul_le_mul_of_nonneg_left h4 (by positivity))
      (mul_le_mul_of_nonneg_left hu hp)).trans (cap_step (by omega))

#print axioms gap_quot
#print axioms gap_bound
end E68.Orbit
