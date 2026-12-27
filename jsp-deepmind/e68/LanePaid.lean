import LaneEval
import Mathlib.Algebra.Polynomial.Eval.Defs
namespace E68.Lane
open Finset PowerSeries E68.Vert E68.Hyper
noncomputable section
set_option maxHeartbeats 1500000
variable {m x D j b : ℕ} {F : Ser} {r : ℝ} {z : Row}
def paidHead (m x D j : ℕ) : ℤ :=
  ∑ i ∈ range (j+1), (if i=0 then 0 else (D:ℤ)^(j-i) * Bins.loads m x D i)

theorem paid_exact (hD : 1 ≤ D) (hp : Bins.Paid m x D j) :
    ((paidHead m x D j):ℝ) = (D:ℝ)^j * head (form m x) j := by
  rw [paidHead,Int.cast_sum,head,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hij : i ≤ j := by simpa using hi
  cases i with
  | zero => simp [form,coeff_zero_X_mul]
  | succ i =>
    rw [ite_eq_right (Nat.succ_ne_zero _),entry,box,←Bins.load hD hp _ hij,Bins.bins]
    have hm : (0:ℝ)<D := by exact_mod_cast hD
    push_cast
    have he : (D:ℝ)^(j-(i+1))*D^(i+1) = D^j := by rw [←pow_add,Nat.sub_add_cancel hij]
    field_simp;linarith only [congrArg (fun t : ℝ => Bins.loads m x D (i+1)*t) he]

theorem put_mk (hz : ∀ n > b, z n = 0) (hF : F.constantCoeff = 0) :
    atS F (mk (re z)) = put b (re z) F := by
  have hh : mk (re z) = put b (re z) (X:Ser) := by
    apply PowerSeries.ext
    intro n
    rw [coeff_mk,show (X:Ser)=lin 1 by simp [lin],Vert.diag]
    split
    · simp
    · rename_i hi;simp [re,hz n (by omega)]
  rw [hh,ins hF]
  simp only [put,map_sum,map_mul,map_pow,toX,toC]

theorem value.made (h : value F r) (hz : ∀ n > b, z n = 0) (hF : F.constantCoeff = 0) :
    value (atS F (mk (re z))) (Vert.eval b z r) := by
  rw [put_mk hz hF]
  exact value.sums _ (fun i _ => (h.pow i).scaled (re z i))

#print axioms paid_exact
#print axioms put_mk
#print axioms value.made
end
end E68.Lane
