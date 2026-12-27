import TorusReverse
import Mathlib.LinearAlgebra.Dual.Lemmas
namespace E68.Torus
open E68.Prism E68.Coupled E68.Sail Polynomial Finset
noncomputable section
set_option maxHeartbeats 2000000

variable {I J : Type} [Fintype I] [Fintype J]

def form (a : I → ℚ) : (I → ℚ) →ₗ[ℚ] ℚ where
  toFun x := ∑ i, a i * x i
  map_add' := by intros;simp [mul_add,sum_add_distrib]
  map_smul' := by
    intro t x
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    apply sum_congr rfl;intros;ring

theorem dual {F : J → I → ℚ} {a : I → ℚ}
    (hf : ∀ x : I → ℚ, (∀ j, (∑ i, F j i * x i) = 0) → (∑ i, a i * x i) = 0) :
    ∃ y : J → ℚ, ∀ i, (∑ j, y j * F j i) = a i := by
  classical
  have ht : (⨅ j, LinearMap.ker (form (F j))) ≤ LinearMap.ker (form a) := by
    intro x hx
    exact hf x (fun j => (iInf_le (fun j => LinearMap.ker (form (F j))) j) hx)
  have he := mem_span_of_iInf_ker_le_ker ht
  obtain ⟨y,hy⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp he
  refine ⟨y,?_⟩
  intro i
  have hh := congrArg (fun z : (I → ℚ) →ₗ[ℚ] ℚ => z (Pi.single i 1)) hy
  simp [form,LinearMap.sum_apply,Pi.single_apply] at hh
  exact hh

def backwards (l : ℕ) (y : Fin (l+1) → ℚ) : Series :=
  ∑ j, kC (y j)*z^(l-j.val)

theorem backwards_at (l : ℕ) (y : Fin (l+1) → ℚ) (f : Series) :
    cf l (f * backwards l y) = ∑ j, y j * cf j.val f := by
  rw [backwards,mul_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm,cf,PowerSeries.coeff_C_mul,PowerSeries.coeff_mul_X_pow',
    ite_eq_left (by omega),Nat.sub_sub_self (by omega)]

theorem pick {l : ℕ} (F : I → J → Series) (a : I → ℚ)
    (hf : ∀ x : I → ℚ,
      (∀ (j : J) (t : Fin (l+1)), ∑ i, cf t.val (F i j) * x i = 0) →
      ∑ i, a i * x i = 0) :
    ∃ Z : J → Series, ∀ i, cf l (pull (F i) Z) = a i := by
  let P : J × Fin (l+1) → I → ℚ := fun j i => cf j.2.val (F i j.1)
  obtain ⟨y,hy⟩ := dual (F:=P) (a:=a) (fun x h => hf x (fun j t => h (j,t)))
  refine ⟨fun j => backwards l (fun t => y (j,t)),?_⟩
  intro i
  rw [pull,map_sum,←hy,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  exact backwards_at _ _ _

def factor (F : I → J → Series) (b : ℕ) (x : I × Fin (b+1)) (j : J) : Series :=
  z^x.2.val * F x.1 j

theorem extract {l b : ℕ} (hb : b ≤ l) (F : I → J → Series) (a : I → ℚ)
    (hf : ∀ x : I × Fin (b+1) → ℚ,
      (∀ (j : J) (t : Fin (l+1)), ∑ i, cf t.val (factor F b i j) * x i = 0) →
      (∑ i, a i.1 * x i) = 0) :
    ∃ Z : J → Series, ∀ i k, l-b ≤ k → k ≤ l → cf k (pull (F i) Z)=a i := by
  obtain ⟨Z,hZ⟩ := pick (l:=l) (factor F b) (fun i => a i.1) hf
  refine ⟨Z,?_⟩
  intro i k hlo hk
  have he := hZ (i,⟨l-k,by omega⟩)
  simp only [pull,factor,mul_assoc,←mul_sum] at he
  rw [cf,PowerSeries.coeff_X_pow_mul',ite_eq_left (by omega),Nat.sub_sub_self hk] at he
  exact he

end
#print axioms dual
#print axioms pick
#print axioms extract
end E68.Torus
