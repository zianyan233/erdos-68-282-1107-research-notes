import TelNewton

namespace E68.Telescope
open Finset Filter
noncomputable section
set_option maxHeartbeats 1000000

def E : ℝ := ∑' n : ℕ, 1/(n.factorial:ℝ)

theorem E_sum : HasSum (fun n : ℕ => 1/(n.factorial:ℝ)) E := by
  have hs : Summable (fun n : ℕ => 1/(n.factorial:ℝ)) := by
    simpa using Real.summable_pow_div_factorial 1
  exact hs.hasSum

theorem E_pos : 0 < E :=
  E_sum.summable.tsum_pos (fun _ => by positivity) 0 (by simp)

def col (j n : ℕ) : ℝ := (n.choose j:ℝ)/n.factorial

theorem col_sum (j : ℕ) : HasSum (col j) (E/j.factorial) := by
  rw [← hasSum_nat_add_iff' j]
  have hz : ∑ n ∈ range j, col j n = 0 := by
    refine sum_eq_zero fun n hn => ?_
    simp [col,Nat.choose_eq_zero_of_lt (mem_range.mp hn)]
  rw [hz,sub_zero]
  apply (E_sum.div_const (j.factorial:ℝ)).congr_fun
  intro n
  have he := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ n+j)
  rw [Nat.add_sub_cancel] at he
  rw [col]
  field_simp
  exact_mod_cast (by nlinarith only [he] :
    (n+j).choose j*n.factorial*j.factorial = (n+j).factorial)

def mass (b : ℕ → ℤ) (D : ℕ) := ∑ j ∈ range D, (b j:ℝ)/j.factorial

def cost (p : ℕ → ℤ) (n : ℕ) : ℝ := (p n:ℝ)/n.factorial

theorem series_sum (b : ℕ → ℤ) (D : ℕ) :
    HasSum (cost (series b D)) (E*mass b D) := by
  induction D with
  | zero =>
    have he : cost (series b 0) = fun _ => 0 := by funext n;simp [cost,series]
    rw [he];simp [mass]
  | succ D ih =>
    rw [mass,sum_range_succ,mul_add,
      show E*((b D:ℝ)/D.factorial) = (b D:ℝ)*(E/D.factorial) by ring]
    apply (ih.add ((col_sum D).mul_left (b D:ℝ))).congr_fun
    intro n
    rw [cost,cost,col,extend,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    ring

def top (b : ℕ → ℤ) (D M : ℕ) : ℤ :=
  (D.factorial:ℤ)*M-∑ j ∈ range D, b j*(↑(D.factorial/j.factorial:ℕ):ℤ)

theorem top_eq (b : ℕ → ℤ) (D M : ℕ) :
    (top b D M:ℝ)/D.factorial = M - mass b D := by
  rw [top,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
    Int.cast_sum,sub_div,mul_div_cancel_left₀ _ (by positivity),div_eq_mul_inv, sum_mul,mass]
  congr 1
  apply sum_congr rfl
  intro j hj
  have he := Nat.factorial_dvd_factorial (mem_range.mp hj).le
  rw [Int.cast_mul,Int.cast_natCast,Nat.cast_div he (by positivity : (j.factorial:ℝ) ≠ 0)]
  field_simp

def build (b : ℕ → ℤ) (D M n : ℕ) :=
  series b D n + top b D M * (n.choose D:ℤ)

theorem build_sum (b : ℕ → ℤ) (D M : ℕ) :
    HasSum (cost (build b D M)) (E*M) := by
  have he : E*M = E*mass b D+(top b D M:ℝ)*(E/D.factorial) := by
    rw [show (top b D M:ℝ)*(E/D.factorial) = E*((top b D M:ℝ)/D.factorial) by ring,top_eq]
    ring
  rw [he]
  apply ((series_sum b D).add ((col_sum D).mul_left (top b D M:ℝ))).congr_fun
  intro n
  rw [cost,cost,col,build,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  ring

theorem build_eq (f : ℕ → ℤ) {D n : ℕ} (hn : n < D) (M : ℕ) :
    build (coeff f) D M n = f n := by
  simp [build,interpolate f hn,Nat.choose_eq_zero_of_lt hn]

end
#print axioms col_sum
#print axioms series_sum
#print axioms top_eq
#print axioms build_sum
end E68.Telescope
