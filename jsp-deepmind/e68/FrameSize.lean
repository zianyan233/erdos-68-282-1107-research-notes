import FrameLower

namespace E68.Frame
open Finset
set_option maxHeartbeats 1350000

theorem room (k r : ℕ) :
    cost r (k*r+1)*r.factorial ≤ (k+2)^2 * (r+k*r+1).factorial := by
  let t := k*r
  have h1 : r+t+3 ≤ (k+2)*(r+2) := by unfold t; nlinarith
  have h2 : r+t+2 ≤ (k+2)*(r+1) := by unfold t;nlinarith
  have hh := cost_fac r (t+1)
  rw [show r+(t+1)+2=r+t+2+1 by omega,Nat.factorial_succ (r+t+2),
    Nat.factorial_succ (r+t+1),Nat.factorial_succ (r+1),Nat.factorial_succ r] at hh
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (r+2)*(r+1) by positivity)
  calc
    _ = (r+t+3)*((r+t+2)*(r+t+1).factorial) := by
      rw [←hh];unfold t;ring
    _ ≤ ((k+2)*(r+2))*(((k+2)*(r+1))*(r+t+1).factorial) :=
      Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ h2)
    _ = _ := by unfold t;ring

theorem lattice_cost {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    cost r (k*r+1)^(k-1) * ((r+1)*r.factorial^k) * (k*r).factorial ≤
      ((k+2)^2)^(k-1) * (r+k*r+1).factorial^k := by
  let t := k*r
  have h1 := Nat.pow_le_pow_left (room k r) (k-1)
  have h2 : (r+1).factorial*t.factorial ≤ (r+t+1).factorial := by
    rw [show r+t+1=r+1+t by omega,←Nat.add_choose_mul_factorial_mul_factorial (r+1) t,
      Nat.mul_assoc]
    exact le_mul_of_one_le_left (Nat.zero_le _) (Nat.choose_pos (by omega))
  have h3 : (r.factorial)^k = r.factorial^(k-1)*r.factorial := by
    rw [←pow_succ,Nat.sub_add_cancel hk]
  calc
    _ = (cost r (k*r+1)*r.factorial)^(k-1)*((r+1).factorial*t.factorial) := by
      rw [h3,Nat.factorial_succ r,mul_pow];unfold t;ring
    _ ≤ _ := (Nat.mul_le_mul h1 h2).trans (le_of_eq (by
      unfold t;rw [mul_pow, mul_assoc,←pow_succ,Nat.sub_add_cancel hk]))

noncomputable section
def budget (k r : ℕ) (B : ℝ) :=
  6*(k:ℝ)*k.factorial*B*(((k:ℝ)+2)^2)^(k-1) ≤ ((r:ℝ)+1)*(r.factorial:ℝ)^k

theorem effective {k r : ℕ} (hk : 1 ≤ k) {a : Fin k → ℤ} {b : ℤ}
    (ha : a ≠ 0 ∨ b ≠ 0) {B : ℝ} (hz : ∀ j, |(a j:ℝ)| ≤ B)
    (he : budget k r B) :
    1/(2*(k.factorial:ℝ)*(cost r (k*r+1):ℝ)^k) ≤ |linear a b| := by
  apply standard_lower hk ha hz
  have hh : (cost r (k*r+1):ℝ)^(k-1) * (((r:ℝ)+1)*(r.factorial:ℝ)^k) * (k*r).factorial ≤
      (((k:ℝ)+2)^2)^(k-1) * ((r+k*r+1).factorial:ℝ)^k := by exact_mod_cast lattice_cost hk r
  unfold budget at he
  have hx := mul_le_mul_of_nonneg_right he (by positivity :
    0 ≤ (cost r (k*r+1):ℝ)^(k-1)*(k*r).factorial)
  have hy : 6*(k:ℝ)*k.factorial*(cost r (k*r+1):ℝ)^(k-1)*B*(k*r).factorial ≤
      ((r+k*r+1).factorial:ℝ)^k := by
    apply le_of_mul_le_mul_left _ (show 0 < (((k:ℝ)+2)^2)^(k-1) by positivity)
    linarith only [hh,hx]
  unfold edge
  field_simp
  linarith

theorem independent {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℤ} {b : ℤ}
    (ha : a ≠ 0 ∨ b ≠ 0) : linear a b ≠ 0 := by
  let B := ∑ j, |(a j:ℝ)|
  have hz (j) : |(a j:ℝ)| ≤ B :=
    single_le_sum (f:=fun i => |(a i:ℝ)|) (fun i _ => abs_nonneg _) (mem_univ j)
  obtain ⟨r,hr⟩ := exists_nat_gt (6*(k:ℝ)*k.factorial*B*(((k:ℝ)+2)^2)^(k-1))
  have he : budget k r B := by
    apply hr.le.trans
    refine le_trans (by linarith : (r:ℝ) ≤ r+1) ?_
    exact le_mul_of_one_le_right (by positivity) (by
      exact_mod_cast (show (1:ℕ) ≤ r.factorial^k from Nat.one_le_pow _ _ (Nat.factorial_pos _)))
  have ht := cost_pos r (k*r+1)
  exact abs_pos.mp (lt_of_lt_of_le (by positivity) (effective hk ha hz he))

#print axioms lattice_cost
#print axioms effective
#print axioms independent
end
end E68.Frame
