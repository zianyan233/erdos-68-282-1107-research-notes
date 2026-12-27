import QuadSwitch

namespace E68.Bands
open E68.Differences Finset
noncomputable section
set_option maxHeartbeats 820000

def coeff (i l : ℕ) : ℝ := ((l.factorial * i.choose l:ℕ):ℝ)
def shiftCost (n d : ℕ) : ℝ := ∑ l ∈ range d, coeff (n+d) l
def source (d n : ℕ) : ℝ := ((n+d).choose d:ℝ)*r 1 n

theorem coeff_step (i l : ℕ) : coeff (i+1) (l+1) = ((i:ℝ)+1)*coeff i l := by
  have ht : (l+1).factorial*(i+1).choose (l+1) = (i+1)*(l.factorial*i.choose l) := by
    rw [Nat.factorial_succ]
    nlinarith only [congrArg (fun m => m*l.factorial) (Nat.add_one_mul_choose_eq i l)]
  unfold coeff
  exact_mod_cast ht

theorem shiftCost_step (n d : ℕ) :
    shiftCost n (d+1) = ((↑(n+d:ℕ):ℝ)+1)*shiftCost n d + 1 := by
  unfold shiftCost
  rw [sum_range_succ',mul_sum,show n+(d+1)=n+d+1 by omega]
  simp only [coeff_step]
  simp [coeff]

theorem shiftEuler (d n : ℕ) :
    r 1 (n+d) = d.factorial*source d n - shiftCost n d := by
  have he : ∀ d, d.factorial*source d n = coeff (n+d) d * r 1 n := by
    intro a; simp [source,coeff,mul_assoc]
  rw [he]
  induction d with
  | zero => simp [shiftCost,coeff]
  | succ d ih =>
    have hx := E68.Adjacent.propagate (by decide : 1 ≤ 1) (n+d)
    rw [pow_one,Nat.cast_add,Nat.cast_one] at hx
    rw [shiftCost_step,show n+(d+1)=n+d+1 by omega,coeff_step]
    nlinarith only [hx,congrArg (fun x : ℝ => ((↑(n+d:ℕ):ℝ)+1)*x) ih]

theorem Δconst (i h : ℕ) (b : ℝ) (u : ℕ → ℝ) :
    Δ h (fun n => b*u n) i = b * Δ h u i := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih => simp only [Δsucc,ih,mul_sub]

theorem Δchoose (l h : ℕ) (hh : l < h) (i : ℕ) :
    Δ h (fun n => (n.choose l:ℝ)) i = 0 := by
  induction l generalizing h i with
  | zero =>
    cases h with
    | zero => omega
    | succ h =>
      rw [← next]
      simp only [Nat.choose_zero_right,sub_self]
      clear hh
      induction h generalizing i with
      | zero => rfl
      | succ h ih => rw [Δsucc,ih,ih,sub_self]
  | succ l ih =>
    obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
    rw [← next]
    have he : (fun n => (n.choose (l+1):ℝ) - ↑((n+1).choose (l+1))) =
        (fun n : ℕ => (-1:ℝ)*n.choose l) := by
      funext j
      rw [Nat.choose_succ_succ',Nat.cast_add]
      ring
    rw [he,Δconst,ih h (by omega),mul_zero]

theorem Δcost (u d : ℕ) (hu : u ≤ d) (i : ℕ) :
    Δ d (fun n => ∑ l ∈ range u, coeff (n+d) l) i = 0 := by
  induction u with
  | zero =>
    simp only [range_zero,sum_empty]
    clear hu
    induction d generalizing i with
    | zero => rfl
    | succ d ih => rw [Δsucc, ih,ih,sub_self]
  | succ u ih =>
    simp only [sum_range_succ,linear,ih (by omega),zero_add]
    unfold coeff
    simp only [Nat.cast_mul]
    rw [Δconst,shift d (fun j => (j.choose u:ℝ)) i d,Δchoose u d (by omega),mul_zero]

/-- 这里的 d! 确实整除两个整数仿射系数，不是仅在实数中归一化。 -/
theorem normalized (n d : ℕ) :
    Δ d (r 1) (n+d) = (d.factorial:ℝ)*Δ d (source d) n := by
  rw [← shift d (r 1) n d]
  simp only [shiftEuler d,Quad.subΔ,Δconst,shiftCost,Δcost d d le_rfl,sub_zero]

def scale (n t : ℕ) : ℕ := (n+1).ascFactorial t
def U : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n+2 => (n+2)*U (n+1)+1

theorem U_succ {n : ℕ} (hn : 1 ≤ n) : U (n+1) = (n+1)*U n + 1 := by
  cases n with
  | zero => omega
  | succ => rfl

theorem scale_succ (n t : ℕ) : scale n (t+1) = (n+t+1)*scale n t := by
  unfold scale
  rw [Nat.ascFactorial_succ,show n+1+t=n+t+1 by omega]

theorem move (n t : ℕ) (hn : 1 ≤ n) :
    (U (n+t):ℝ)+r 1 (n+t) = (scale n t:ℝ)*((U n:ℝ)+r 1 n) := by
  induction t with
  | zero => simp [scale]
  | succ t ih =>
    have hx := E68.Adjacent.propagate (by decide : 1 ≤ 1) (n+t)
    rw [pow_one] at hx
    rw [scale_succ,show n+(t+1)=n+t+1 by omega,U_succ (by omega : 1 ≤ n+t)]
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul] at hx ⊢
    nlinarith only [hx,congrArg (fun x : ℝ => ((n:ℝ)+t+1)*x) ih]

end
#print axioms normalized
#print axioms move
end E68.Bands
