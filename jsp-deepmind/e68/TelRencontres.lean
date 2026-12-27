import TelGate
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Combinatorics.Derangements.Finite

namespace E68.Telescope
open Finset
noncomputable section
set_option maxHeartbeats 950000

def R (r j : ℕ) : ℤ := (r.choose j:ℤ) * numDerangements (r-j)
def score (f : ℕ → ℤ) (r : ℕ) := ∑ j ∈ range (r+1), R r j * f j

theorem R_succ {r j : ℕ} (hj : j ≤ r+1) :
    R (r+1) j = ((r:ℤ)+1)*R r j + (-1:ℤ)^(r+1-j)*(r+1).choose j := by
  by_cases hl : j = r+1
  · simp [hl,R]
  have h := Nat.choose_mul_succ_eq r j
  have he : (r.choose j:ℤ)*(r+1) = ((r+1).choose j:ℤ)*((r-j:ℕ)+1:ℤ) := by
    exact_mod_cast (by rw [h,show r+1-j=r-j+1 by omega] :
      r.choose j*(r+1) = (r+1).choose j*(r-j+1))
  rw [R,R,show r+1-j=r-j+1 by omega,numDerangements_succ,pow_succ]
  linear_combination - (numDerangements (r-j):ℤ)*he

theorem coeff_iter (f : ℕ → ℤ) (r : ℕ) : coeff f r = (fwdDiff 1)^[r] f 0 := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih => rw [coeff,Function.iterate_succ_apply];exact ih _

theorem score_succ (f : ℕ → ℤ) (r : ℕ) :
    score f (r+1) = (r+1:ℤ)*score f r + coeff f (r+1) := by
  have he : score f r = ∑ j ∈ range (r+1+1), R r j*f j := by
    rw [sum_range_succ,score]
    simp [R]
  rw [he,score,coeff_iter,fwdDiff_iter_eq_sum_shift,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  rw [R_succ (by have := mem_range.mp hj;omega)]
  simp only [smul_eq_mul,mul_one,zero_add]
  ring

theorem score_mass (f : ℕ → ℤ) (r : ℕ) :
    (score f r:ℝ) = (r.factorial:ℝ)*mass (coeff f) (r+1) := by
  induction r with
  | zero => simp [score,R,mass,coeff]
  | succ r ih =>
    rw [score_succ,Int.cast_add,Int.cast_mul,Int.cast_add,Int.cast_one,Int.cast_natCast,ih,
      mass,mass,sum_range_succ _ (r+1),Nat.factorial_succ r,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp

theorem score_one (r : ℕ) : score (fun _ => 1) r = r.factorial := by
  have hz (j : ℕ) : coeff (fun _ => 0) j = 0 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [coeff,show diff (fun _ => 0) = fun _ => 0 by funext n;simp [diff]];exact ih
  induction r with
  | zero => simp [score,R]
  | succ r ih =>
    rw [score_succ,ih,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,coeff,
      show diff (fun _ => 1) = fun _ => 0 by funext n;simp [diff],hz,add_zero]

theorem Z_score (r M : ℕ) (u : ℤ) :
    Z (r+1) M u = (r+1:ℤ)*((r.factorial:ℤ)*M-score (data M u) r) := by
  have he := top_eq (coeff (data M u)) (r+1) M
  have hp : (0:ℝ) < (r+1).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [div_eq_iff hp.ne',Nat.factorial_succ r,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at he
  rw [Z,← Int.cast_inj (α:=ℝ)]
  rw [he,Int.cast_mul,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
    Int.cast_add,Int.cast_one,Int.cast_natCast,score_mass]
  ring

def ticket (M : ℕ) : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | n+2 => M+(cut M n:ℤ)

def gross (r M : ℕ) := score (ticket M) r

theorem rencontres {r : ℕ} (hr : 1 ≤ r) (M : ℕ) (u : ℤ) :
    Z (r+1) M u = (r+1:ℤ)*(gross r M-u*R r 1) := by
  have hx : ∀ j, R r j * data M u j =
      M*(R r j * 1) + (if j=1 then u*R r 1 else 0) - R r j * ticket M j := by
    intro j
    match j with
    | 0 => simp [data,ticket,mul_comm]
    | 1 => simp [data,ticket];ring
    | n+2 =>
      rw [data,ticket,ite_eq_right (by omega : n+2 ≠ 1)];ring
  have he : score (data M u) r = M*score (fun _ => 1) r + u*R r 1-gross r M := by
    unfold gross score
    simp_rw [hx]
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_ite_eq',ite_eq_left (mem_range.mpr (by omega))]
  rw [Z_score,he,score_one];ring

end
#print axioms R_succ
#print axioms score_succ
#print axioms score_mass
#print axioms rencontres
end E68.Telescope
