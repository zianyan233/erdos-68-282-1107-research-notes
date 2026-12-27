import CoupledFlow
namespace E68.Coupled
open Matrix Finset Polynomial
noncomputable section
set_option maxHeartbeats 2000000
variable {ι : Type} [Fintype ι]

abbrev Series := PowerSeries ℚ
def jet (G : ι → Series) (Q : Row ι) : Series :=
  ∑ i, (Q i:Series)*G i

def solves (S : Sys ι) (G : ι → Series) :=
  ∀ i, PowerSeries.X * PowerSeries.derivative (G i) =
    PowerSeries.X * (∑ j, PowerSeries.C (S.A i j) * G j) -
      PowerSeries.C (S.wt i : ℚ) * G i

theorem coe_sum {α : Type} (s : Finset α) (a : α → Poly) :
    ((∑ i ∈ s, a i : Poly) : Series) = ∑ i ∈ s, (a i:Series) :=
  map_sum Polynomial.coeToPowerSeries.ringHom a s

theorem jet_add (G : ι → Series) (Q R : Row ι) :
    jet G (Q+R) = jet G Q + jet G R := by
  simp only [jet,Pi.add_apply,Polynomial.coe_add,add_mul,sum_add_distrib]

theorem jet_scale (G : ι → Series) (Q : Row ι) (d : Poly) :
    jet G (d • Q) = (d:Series) * jet G Q := by
  simp only [jet,Pi.smul_apply,smul_eq_mul,Polynomial.coe_mul,mul_sum,mul_assoc]

theorem jet_sum {α : Type} (s : Finset α) (G : ι → Series) (Q : α → Row ι) :
    jet G (∑ i ∈ s, Q i) = ∑ i ∈ s, jet G (Q i) := by
  simp only [jet,Finset.sum_apply,coe_sum,Finset.sum_mul]
  rw [sum_comm]

theorem jet_push {G : ι → Series} {S : Sys ι} (hg : solves S G) (Q : Row ι) :
    jet G (flow S Q) = PowerSeries.X * PowerSeries.derivative (jet G Q) := by
  have h (i) :
      PowerSeries.X * PowerSeries.derivative ((Q i:Series)*G i) =
        (PowerSeries.X * (derivative (Q i):Series) -
          PowerSeries.C (S.wt i : ℚ) * (Q i:Series))*G i +
        ∑ j, (PowerSeries.X * ((Q i:Series) * PowerSeries.C (S.A i j))) * G j := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,PowerSeries.derivative_coe]
    have ht := hg i
    simp only [mul_sum] at ht
    rw [mul_add,←mul_assoc, mul_comm PowerSeries.X (Q i:Series),mul_assoc,ht,mul_sub,mul_sum]
    have hx (j) : (Q i:Series) * (PowerSeries.X * (PowerSeries.C (S.A i j) * G j)) =
        PowerSeries.X * ((Q i:Series) * PowerSeries.C (S.A i j)) * G j := by ring
    simp_rw [hx]
    ring
  unfold jet
  rw [map_sum,mul_sum]
  simp_rw [h]
  rw [sum_add_distrib,sum_comm (s:=univ) (t:=univ) (f:=fun i j =>
    PowerSeries.X * ((Q i:Series) * PowerSeries.C (S.A i j)) * G j),←sum_add_distrib]
  refine sum_congr rfl ?_
  intro j _
  simp only [flow,Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_add,coe_sum,
    Polynomial.coe_X,Polynomial.coe_C]
  rw [add_sub_right_comm,add_mul,mul_sum,Finset.sum_mul]

theorem euler_coeff (f : Series) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative f) =
      n * PowerSeries.coeff n f := by
  cases n
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast;ring

theorem jet_flow {G : ι → Series} {S : Sys ι} (hg : solves S G) (Q : Row ι) (n : ℕ) :
    PowerSeries.coeff n (jet G (flow S Q)) = n * PowerSeries.coeff n (jet G Q) := by
  rw [jet_push hg,euler_coeff]

#print axioms jet_push
#print axioms jet_flow
end
end E68.Coupled
