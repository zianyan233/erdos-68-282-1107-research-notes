import FibreJensen
import ReturnKernel
/-! BA2：按剩余类条件化，质量不随模数损失。 -/
noncomputable section
namespace Erdos1107.Fibre
open Finset
open scoped ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J]

def mass (u : I → J → ℝ) (i : I) : ℝ := ∑ j, u i j
def pair (u : I → J → ℝ) (i : I) (j k : J) := (u i j * u i k)/mass u i
def W (v : I → ℝ) (z : I → ℂ) := ∑ i, ‖z i‖^2/v i

theorem dominate (v : I → ℝ) (z : I → ℂ) (hv : ∀ i, 0<v i) (ht : ∑ i, v i=1) :
    ‖∑ i, z i‖^2 ≤ W v z := by
  have h := weighted (s:=univ) 1 (fun i => ‖z i‖) v
    (fun i _ => norm_nonneg _) (fun i _ => hv i)
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _) ?_
  simpa [ht,W] using h

theorem total_pair (u : I → J → ℝ) (hv : ∀ i, 0 < mass u i) :
    ∑ i, ∑ j, ∑ k, pair u i j k=∑ i, mass u i := by
  refine sum_congr rfl fun i _ => ?_
  simp only [pair,←Erdos1107.Fibre.sum_div,←mul_sum,←sum_mul]
  change (mass u i*mass u i)/mass u i=mass u i
  exact mul_div_cancel_right₀ _ (hv i).ne'

theorem tiny_diag (u : I → J → ℝ) {m : ℝ} (hv : ∀ i, 0 < mass u i)
    (h0 : ∀ i j, 0≤u i j) (h1 : ∀ i j, u i j≤m) :
    ∑ i, ∑ j, pair u i j j ≤ Fintype.card I*m := by
  have h (i : I) : ∑ j, pair u i j j ≤ m := by
    simp only [pair,←Erdos1107.Fibre.sum_div]
    rw [div_le_iff₀ (hv i)]
    unfold mass
    rw [mul_sum]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h1 i j) (h0 i j)
  exact (sum_le_sum fun i _ => h i).trans (by simp)

theorem expansion (u : I → J → ℝ) (z : I → J → ℂ) :
    (↑(W (mass u) (fun i => ∑ j, (u i j:ℂ)*z i j)) : ℂ) =
      ∑ i, ∑ j, ∑ k, (pair u i j k:ℂ)*(z i j*conj (z i k)) := by
  unfold W
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  have e (x : ℂ) : ((‖x‖^2:ℝ):ℂ)=x*conj x := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_div,e,map_sum]
  simp only [sum_mul,mul_sum,div_eq_mul_inv]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  simp only [pair,map_mul,Complex.conj_ofReal,Complex.ofReal_div,Complex.ofReal_mul]
  rw [div_eq_mul_inv]
  ring

#print axioms dominate
#print axioms total_pair
#print axioms tiny_diag
#print axioms expansion
end Erdos1107.Fibre
