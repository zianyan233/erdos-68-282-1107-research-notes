import ArcExit
namespace E68.Arc
open Finset E68.Hyper
noncomputable section
set_option maxHeartbeats 1500000
variable {m n : ℕ} {c : ℚ}

theorem comparison (hm : 1 ≤ m) (hn : 3 ≤ n) (h : tag m n c ≠ 0) :
    let D : ℝ := (tag m n c).den
    D*((n.factorial:ℝ)*|(c:ℝ)-S| - (2*(n:ℝ)+3)) ≤ size (cross m n c) ∧
    size (cross m n c) ≤ D*((n.factorial:ℝ)*|(c:ℝ)-S| + (2*(n:ℝ)+4)) := by
  dsimp
  obtain ⟨h1,h2⟩ := rest hm hn
  have ht : (tag m n c:ℝ) = (n.factorial:ℝ)*((c:ℝ)-S) + (n.factorial:ℝ)*(S-(cut m n:ℝ)) := by
    rw [tag,Rat.cast_mul,Rat.cast_sub,Rat.cast_natCast];ring
  rw [project,ratio _ h,←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n.factorial),←abs_mul,ht]
  have hd := Nat.cast_nonneg (α:=ℝ) (tag m n c).den
  set u : ℝ := (n.factorial:ℝ)*((c:ℝ)-S)
  set v : ℝ := (n.factorial:ℝ)*(S-(cut m n:ℝ))
  constructor
  · apply mul_le_mul_of_nonneg_left _ hd
    apply le_trans _ (le_max_right _ _)
    have h3 := abs_sub_abs_le_abs_sub u (u+v)
    rw [show u-(u+v) = -v by ring,abs_neg,abs_of_pos h1] at h3
    linarith
  · apply mul_le_mul_of_nonneg_left _ hd
    have h3 := abs_add_le u v
    rw [abs_of_pos h1] at h3
    have h4 := abs_add_le (u+v) 1
    rw [abs_one] at h4
    apply max_le <;> linarith

theorem paidSize {D : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n)
    (hc : (c:ℝ) = ∑' n : ℕ, 1 / ((n+2).factorial - 1 : ℝ))
    (hd : 0 < D) (hg : n.factorial ∣ D) (hu : (cut m n).den ∣ D) :
    (n.factorial:ℝ) * size (cross m n c) < c.den*(D:ℝ)*(2*n+4) := by
  have h1 : (tag m n c).den ∣ c.den * ((n.factorial:ℚ)*cut m n).den := by
    unfold tag
    rw [mul_sub]
    apply (Rat.sub_den_dvd _ _).trans
    apply Nat.mul_dvd_mul_right
    simpa using Rat.mul_den_dvd (n.factorial:ℚ) c
  have h2 : n.factorial * ((n.factorial:ℚ)*cut m n).den ∣ D := by
    obtain ⟨v,hv⟩ := hg
    have he := commonPart (a:=(cut m n).den) (b:=n.factorial) (c:=v)
      (by rw [mul_comm,←hv];exact hu)
    rw [Nat.gcd_comm] at he
    conv_lhs at he => rw [strip (cut m n) n.factorial]
    have hh := Nat.gcd_pos_of_pos_left (cut m n).den (Nat.factorial_pos n)
    have hj := Nat.dvd_of_mul_dvd_mul_right hh he
    rw [hv]
    exact Nat.mul_dvd_mul_left _ hj
  have h6 : n.factorial * (tag m n c).den ≤ c.den * D := by
    apply Nat.le_of_dvd (Nat.mul_pos c.den_pos hd)
    apply (Nat.mul_dvd_mul_left n.factorial h1).trans
    rw [Nat.mul_left_comm]
    exact Nat.mul_dvd_mul_left _ h2
  have hs := mul_lt_mul_of_pos_left (cap hm hn hc).2 (show 0 < (n.factorial:ℝ) by positivity)
  rw [←mul_assoc] at hs
  exact lt_of_lt_of_le hs (mul_le_mul_of_nonneg_right (by exact_mod_cast h6) (by positivity))

#print axioms comparison
#print axioms paidSize
end
end E68.Arc
