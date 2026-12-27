import SlideFlow
namespace E68.Slide
open Finset E68.Coupled Polynomial
noncomputable section
set_option maxHeartbeats 1550000

variable {u : ℕ → ℕ} {K n r H J s : ℕ} {v : Slot K r → ℤ}

def U (K n r H J : ℕ) :=
  (r+J+1)*(rate K n (r+J)^J * (r.factorial*H) * K^n)

theorem climb (hu : Fits u K n) (hp : 0 < K) (hv : ∀ x, |v x| ≤ H) (hs : s ≤ J) :
    BlockCap (tower (sys u K) (build v) s) n r (rate K n (r+J)^s * (r.factorial*H)) := by
  induction s with
  | zero =>
    rw [tower,pow_zero,one_mul]
    exact initial hp n hv
  | succ s ih =>
    rw [tower,pow_succ',mul_assoc]
    exact rise hu hp (ih (by omega)) (fun i =>
      (tower_deg _ (built v) s i).trans (by omega))

theorem column (hu : Fits u K n) (hp : 0 < K) (hv : ∀ x, |v x| ≤ H) (hs : s ≤ J)
    (a : Key K) :
    Small ((r.factorial:ℚ)*(tower (sys u K) (build v) s a).eval 1) (U K n r H J) := by
  let P := tower (sys u K) (build v) s a
  have hd : P.natDegree ≤ r+J := (tower_deg _ (built v) s a).trans (by omega)
  have ht : 0 < rate K n (r+J) := by unfold rate;omega
  rw [eval_eq_sum_range,mul_sum]
  simp only [one_pow,mul_one]
  exact ((Small.sigma (fun j _ => climb hu hp hv hs a j))).mono (by
    rw [U,card_range]
    exact Nat.mul_le_mul (Nat.succ_le_succ hd)
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ht hs)) (mass_le hp n a)))

#print axioms column
end
end E68.Slide
