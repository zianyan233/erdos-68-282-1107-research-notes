import BridgePhi
import CoupledMinor
namespace E68.Bridge
open E68.Coupled Polynomial
noncomputable section
set_option maxHeartbeats 1500000

def raw (N : ℕ) : ℕ → Poly
 | 0 => 1
 | h+1 => (C ((N:ℚ)+h+1)-X)*raw N h - X*derivative (raw N h)

theorem raw_der (N h : ℕ) :
    derivative (raw N (h+1)) = -C ((h:ℚ)+1)*raw N h := by
  induction h with
  | zero => simp [raw]
  | succ h ih =>
    rw [raw,derivative_sub,derivative_mul,derivative_sub,derivative_C,derivative_X,
      derivative_mul,derivative_X,ih,derivative_mul,derivative_neg,derivative_C]
    conv => lhs; rw [raw]
    conv => rhs; rw [raw]
    push_cast
    simp only [map_add,map_one]
    ring

theorem raw_rec (N h : ℕ) :
    raw N (h+2) = (C ((N:ℚ)+h+2)-X)*raw N (h+1)+ C ((h:ℚ)+1)*X*raw N h := by
  rw [raw,raw_der];push_cast;ring

theorem raw_equation (N h : ℕ) :
    X*derivative (derivative (raw N h)) + (X-C ((N:ℚ)+h))*derivative (raw N h) -
    C (h:ℚ)*raw N h = 0 := by
  have hd := raw_der N h
  rw [raw,derivative_sub,derivative_mul,derivative_sub,derivative_C,derivative_X,
      derivative_mul,derivative_X] at hd
  simp only [map_add,map_one] at hd ⊢
  linear_combination -hd

theorem raw_zero (N h : ℕ) :
    (N.factorial:ℚ) * eval 0 (raw N h) = ((N+h).factorial:ℚ) := by
  induction h with
  | zero => simp [raw]
  | succ h ih =>
    rw [raw,←Nat.add_assoc N h 1,Nat.factorial_succ]
    simp only [eval_sub,eval_mul,eval_X,eval_C,zero_mul,sub_zero]
    push_cast
    linear_combination ((N:ℚ)+h+1)*ih

theorem raw_one (N h : ℕ) :
    eval 1 (raw N h) = (Transfer.P N h:ℚ) := by
  induction h using Nat.twoStepInduction with
  | zero => simp [raw,Transfer.P]
  | one => simp [raw,Transfer.P]
  | more h ih ih' =>
    rw [raw_rec,Transfer.P]
    simp only [eval_add,eval_mul,eval_sub,eval_C,eval_X,ih,ih']
    push_cast; ring

theorem raw_ne (N h : ℕ) : raw N h ≠ 0 := by
  intro he
  have hx := raw_zero N h
  rw [he,eval_zero,mul_zero] at hx
  exact (show (0:ℚ) < (N+h).factorial by positivity).ne hx

theorem raw_degree (N h : ℕ) : (raw N h).natDegree = h := by
  induction h with
  | zero => simp [raw]
  | succ h ih =>
    have he : derivative (raw N (h+1)) ≠ 0 := by
      rw [raw_der]
      exact mul_ne_zero (neg_ne_zero.mpr (C_ne_zero.mpr (by positivity))) (raw_ne _ _)
    have hp : (raw N (h+1)).natDegree ≠ 0 := fun hz => he (derivative_eq_zero.mpr hz)
    have hh := natDegree_derivative (raw N (h+1))
    rw [raw_der,neg_mul,natDegree_neg,natDegree_C_mul (by positivity),ih] at hh
    omega

def scaleP (N h : ℕ) : Poly :=
  C ((N.factorial:ℚ)/(N+h).factorial) * raw N h

theorem scaleP_zero (N h : ℕ) : eval 0 (scaleP N h) = 1 := by
  rw [scaleP,eval_mul,eval_C];field_simp
  exact raw_zero N h

theorem K0 (n h : ℕ) : K n h h = (↑(eval 1 (scaleP (n+h) h):ℚ):ℝ) := by
  rw [scaleP,eval_mul,eval_C,raw_one,K,b]
  push_cast;ring

theorem K1 (n h : ℕ) : K n h (h+1) =
    (b n h:ℝ) * K n h h - (↑(eval 1 (derivative (scaleP (n+h) h)):ℚ):ℝ) := by
  have he := raw_one (n+h) (h+1)
  rw [raw,eval_sub,eval_mul,eval_sub,eval_X,eval_C,raw_one,eval_mul,eval_X] at he
  have hr := congrArg (fun x : ℚ => (x:ℝ)) he
  rw [K,K,b,scaleP,derivative_mul,derivative_C,zero_mul,zero_add,eval_mul,eval_C]
  push_cast at hr ⊢
  field_simp
  linear_combination -hr

end
#print axioms raw_equation
#print axioms raw_degree
#print axioms K0
#print axioms K1
end E68.Bridge
