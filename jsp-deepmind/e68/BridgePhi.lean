import BridgeRow
namespace E68.Bridge
open E68.Quad E68.Differences E68.Transfer
noncomputable section
set_option maxHeartbeats 1300000

theorem atom_diff (t i h : ℕ) :
    Δ h (piece 1 t) i =
      (t+1).ascFactorial h * (i.factorial:ℝ) / (i+(t+1)+h).factorial := by
  induction h generalizing i with
  | zero => simp [Δ,piece]
  | succ h ih =>
    rw [Δsucc,ih,ih,Nat.ascFactorial_succ,
      show i+1+(t+1)+h=i+(t+1)+h+1 by omega,←Nat.add_assoc (i+(t+1)) h 1,
      Nat.factorial_succ (i+(t+1)+h),Nat.factorial_succ i]
    push_cast
    field_simp
    ring

def hc (n h t : ℕ) : ℝ :=
  ((h+t).factorial:ℝ)*(b n h+1).factorial /
    ((h.factorial:ℝ)*t.factorial*(b n h+1+t).factorial)

theorem atom_scale (n h t : ℕ) :
    tau n h * Δ h (piece 1 t) (n+h) / h.factorial = hc n h t := by
  have he : (t.factorial:ℝ) * (t+1).ascFactorial h = (h+t).factorial := by
    exact_mod_cast (show t.factorial * (t+1).ascFactorial h = (h+t).factorial by
      rw [Nat.factorial_mul_ascFactorial,Nat.add_comm])
  rw [atom_diff,tau,hc,show n+h+(t+1)+h=b n h+1+t by unfold b; omega]
  field_simp
  rw [mul_comm]; exact he

theorem atom_next (n h t : ℕ) :
    tau n h * Δ (h+1) (piece 1 t) (n+h) / h.factorial = (↑(t+1:ℕ):ℝ)*hc n h (t+1) := by
  have he : (t.factorial:ℝ) * (t+1).ascFactorial (h+1) = (h+(t+1)).factorial := by
    exact_mod_cast (show t.factorial * (t+1).ascFactorial (h+1) = (h+(t+1)).factorial by
      rw [Nat.factorial_mul_ascFactorial,show t+(h+1)=h+(t+1) by omega])
  rw [atom_diff,tau,hc,show n+h+(t+1)+(h+1)=b n h+1+(t+1) by unfold b; omega,
    Nat.factorial_succ t,Nat.cast_mul]
  field_simp
  rw [mul_comm]; exact he

theorem phi_sum (n h : ℕ) :
    HasSum (hc n h) (phi n h h) := by
  have hx := ((sum_diff (by decide : 1 ≤ 1) h (n+h)).mul_left (tau n h)).div_const
    (h.factorial:ℝ)
  exact hx.congr_fun (fun t => (atom_scale n h t).symm)

theorem phi_Dsum (n h : ℕ) :
    HasSum (fun t : ℕ => (t:ℝ)*hc n h t) (phi n h (h+1)) := by
  rw [←hasSum_nat_add_iff' 1,Finset.sum_range_one,Nat.cast_zero,zero_mul,sub_zero]
  have hx := ((sum_diff (by decide : 1 ≤ 1) (h+1) (n+h)).mul_left (tau n h)).div_const
    (h.factorial:ℝ)
  exact hx.congr_fun (fun t => (atom_next n h t).symm)

theorem hc_step (n h t : ℕ) :
    ((t:ℝ)+1)*(b n h+2+t:ℝ)*hc n h (t+1) = (h+t+1:ℝ)*hc n h t := by
  rw [hc,hc,←Nat.add_assoc,←Nat.add_assoc,
    Nat.factorial_succ t,Nat.factorial_succ (h+t),Nat.factorial_succ (b n h+1+t)]
  push_cast
  field_simp
  ring

end
#print axioms atom_diff
#print axioms phi_sum
#print axioms phi_Dsum
#print axioms hc_step
end E68.Bridge
