import SlideValue
namespace E68.Slide
open Finset E68.Coupled Polynomial
noncomputable section
set_option maxHeartbeats 1300000

variable {f : Series} {x : ℝ}

theorem Reads.move (h : Reads f x) (m : ℕ) : Reads (PowerSeries.X^m * f) x := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [pow_succ',mul_assoc,Reads,←hasSum_nat_add_iff' 1,sum_range_one,
      PowerSeries.coeff_zero_X_mul,Rat.cast_zero,sub_zero]
    exact HasSum.congr_fun ih (by intro j;rw [PowerSeries.coeff_succ_X_mul])

theorem Reads.scale (h : Reads f x) (P : Poly) :
    Reads ((P:Series)*f) ((↑(P.eval 1:ℚ):ℝ)*x) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.coe_add,add_mul,eval_add,Rat.cast_add,add_mul]
    exact HasSum.congr_fun (HasSum.add hp hq) (by intro j;rw [map_add,Rat.cast_add])
  | monomial m a =>
    rw [←C_mul_X_pow_eq_monomial,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_pow,
      Polynomial.coe_X,mul_assoc,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one]
    exact HasSum.congr_fun (HasSum.mul_left (a:ℝ) (h.move m))
      (by intro j;rw [PowerSeries.coeff_C_mul,Rat.cast_mul])

variable {ι : Type} [Fintype ι]

theorem read_jet {G : ι → Series} {v : ι → ℝ} (h : ∀ i, Reads (G i) (v i)) (P : Row ι) :
    Reads (jet G P) (∑ i, (↑((P i).eval 1:ℚ):ℝ)*v i) := by
  have hx (i) := (h i).scale (P i)
  unfold Reads at hx
  apply (hasSum_sum (s:=univ) (fun i _ => hx i)).congr_fun
  intro j
  rw [jet,map_sum,Rat.cast_sum]

theorem read_scaled {G : ι → Series} {v : ι → ℝ} (h : ∀ i, Reads (G i) (v i))
    (P : Row ι) {r : ℕ} {w : ι → ℤ}
    (hw : ∀ i, (r.factorial:ℚ)*(P i).eval 1 = w i) :
    HasSum (fun t => (r.factorial:ℝ)*(↑(PowerSeries.coeff t (jet G P):ℚ):ℝ))
      (∑ i, (w i:ℝ)*v i) := by
  have hw' (i) : (r.factorial:ℝ)*(↑((P i).eval 1:ℚ):ℝ) = w i := by exact_mod_cast hw i
  have hu := HasSum.mul_left (r.factorial:ℝ) (read_jet h P)
  rw [mul_sum] at hu
  simp only [←mul_assoc,hw'] at hu
  exact hu

#print axioms read_jet
#print axioms read_scaled
end
end E68.Slide
