import TransDen
import NormDiff

namespace E68.Transfer
open E68.Differences E68.Normalize
set_option maxHeartbeats 1350000

theorem DY (n h : ℕ) :
    D (h+2) (Y 1) n = ((h:ℤ)+1)*D h (Y 1) n - (n+h+1:ℤ)*D (h+1) (Y 1) n := by
  have hs (l i : ℕ) : D l (fun j => Y 1 (j+1)) i = D l (Y 1) (i+1) := by
    induction l generalizing i with
    | zero => rfl
    | succ l ih => rw [D,ih,ih];rfl
  have he : (fun i : ℕ => ((i:ℤ)-(-1))*Y 1 i) = fun i => Y 1 (i+1)+(-1) := by
    funext i;rw [Y_step,pow_one];ring
  have hc (l j : ℕ) : D (l+1) (fun _ => -1) j = 0 := by
    induction l generalizing j with
    | zero => simp [D]
    | succ l ih => rw [D,ih,ih,sub_zero]
  have hx := D_Mul (Y 1) (-1) h n
  rw [he,D_linear,hs,hc,add_zero] at hx
  rw [D,hx,D];ring

theorem Ypair (n h : ℕ) :
    (P n h:ℤ)*Y 1 n + Q n h = (-1:ℤ)^h * D h (Y 1) n := by
  induction h using Nat.twoStepInduction with
  | zero => simp [P,Q,D]
  | one => simp only [P,Q,Nat.cast_one,D,Y_step,pow_one];ring
  | more h ih ih' =>
    rw [P,Q,DY,pow_succ (-1:ℤ) (h+1),pow_succ]
    push_cast
    rw [pow_succ] at ih'
    linear_combination ((h:ℤ)+1)*ih + ((n:ℤ)+h+1)*ih'

def U (n h : ℕ) := (n+h).choose n * h.factorial
def Z (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => 1+(n+h+1)*Z n h

theorem Ufac (n h : ℕ) : U n h * n.factorial = (n+h).factorial := by
  rw [U,Nat.add_comm n h,Nat.add_choose_mul_factorial_mul_factorial]

theorem Ustep (n h : ℕ) : U n (h+1) = (n+h+1)*U n h := by
  apply mul_right_cancel₀ (Nat.factorial_pos n).ne'
  rw [Ufac,mul_assoc,Ufac,←Nat.add_assoc,Nat.factorial_succ]

theorem Yshift (n h : ℕ) : Y 1 (n+h) = (U n h:ℤ)*Y 1 n + Z n h := by
  induction h with
  | zero => simp [U,Z]
  | succ h ih =>
    rw [← Nat.add_assoc,Y_step,pow_one,ih,Ustep,Z];push_cast;ring

theorem rshift (n h : ℕ) : r 1 (n+h) = U n h*r 1 n - Z n h := by
  induction h with
  | zero => simp [U,Z]
  | succ h ih =>
    rw [←Nat.add_assoc,eq_sub_iff_add_eq.mpr (r_step (n+h))]
    rw [ih,Ustep,Z];push_cast;ring

def u (n h l : ℕ) := (n+h).choose n * P (n+h) l
def v (n h l : ℕ) := (Z n h * P (n+h) l + Q (n+h) l) / h.factorial

theorem ufac (n h l : ℕ) : h.factorial * u n h l = U n h * P (n+h) l := by
  rw [U,u];ring

theorem vfac {h l : ℕ} (hl : h ≤ l) (n : ℕ) :
    h.factorial * v n h l = Z n h * P (n+h) l + Q (n+h) l := by
  rw [v]
  apply Nat.mul_div_cancel'
  have hx : (h.factorial:ℤ) ∣ (P (n+h) l:ℤ)*Y 1 (n+h) + Q (n+h) l := by
    rw [Ypair]
    exact dvd_mul_of_dvd_right
      (dvd_trans (by exact_mod_cast Nat.factorial_dvd_factorial hl : (h.factorial:ℤ) ∣ (l.factorial:ℤ))
        (Y_dvd (by decide : 1 ≤ 1) l _)) _
  have he : (h.factorial:ℤ) ∣ (Z n h:ℤ)*P (n+h) l + Q (n+h) l := by
    rw [Yshift] at hx
    convert dvd_sub hx (dvd_mul_of_dvd_left
      (show (h.factorial:ℤ) ∣ U n h by exact_mod_cast (dvd_mul_left _ ((n+h).choose n)))
       ((P (n+h) l:ℤ)*Y 1 n)) using 1
    ring
  exact_mod_cast he

theorem shifted {h l : ℕ} (hl : h ≤ l) (n : ℕ) :
    h.factorial*((u n h l:ℝ)*r 1 n-v n h l) = (-1:ℝ)^l*Δ l (r 1) (n+h) := by
  rw [mul_sub,←mul_assoc,←Nat.cast_mul,←Nat.cast_mul,ufac,vfac hl]
  have hx := pair_spec (n+h) l
  rw [rshift] at hx
  push_cast
  linear_combination hx

#print axioms Ypair
#print axioms vfac
#print axioms shifted
end E68.Transfer
