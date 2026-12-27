import SpineEuler
import Mathlib.LinearAlgebra.BilinearForm.Properties
namespace E68.Spine
open Finset
noncomputable section
set_option maxHeartbeats 1700000

theorem trace_zero {I E : Type} [Fintype I] [AddCommGroup E] [Module ℚ E]
    (e : I → E) (h : ∀ f : E →ₗ[ℚ] ℚ, ∑ i, f (e i) • e i=0) :
    ∀ i, e i=0 := by
  intro i
  by_contra hn
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℚ hn
  have he := congrArg f (h f)
  rw [map_zero,map_sum] at he
  simp only [map_smul,smul_eq_mul] at he
  have ht := single_le_sum (f:=fun j => f (e j)*f (e j)) (fun j _ =>
    mul_self_nonneg _) (mem_univ i)
  rw [hf,he] at ht
  norm_num at ht

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem horizontal {B : LinearMap.BilinForm F V} (hB : B.Nondegenerate)
    {chi : Module.Dual F V} (hn : chi ≠ 0) {D : F → F} {A : V → V}
    (h : ∀ x y, D (B x y) = B (A x) y + B x (A y))
    (hc : ∀ x, D (chi x) = chi (A x)) :
    ∃ t : V, t ≠ 0 ∧ A t=0 ∧ ∀ x, B t x=chi x := by
  let t := (B.toDual hB).symm chi
  have he : ∀ x, B t x=chi x := fun x => LinearMap.BilinForm.apply_toDual_symm_apply chi x
  refine ⟨t,?_,?_,he⟩
  · intro ht
    apply hn;ext x;rw [←he,ht,map_zero]
  · apply (B.toDual hB).injective
    ext x
    change B (A t) x = B 0 x
    have ht := h t x
    rw [he,he,hc] at ht
    rw [map_zero,LinearMap.zero_apply]
    exact add_right_cancel (ht.symm.trans (zero_add _).symm)

theorem sole {B : LinearMap.BilinForm F V} (hB : B.Nondegenerate)
    {chi : Module.Dual F V} (hn : chi ≠ 0) {D : F → F} {A : V → V}
    (h : ∀ x y, D (B x y) = B (A x) y + B x (A y))
    (hc : ∀ x, D (chi x) = chi (A x))
    {I : Type} (off : I → Module.Dual F V)
    (hz : ∀ x, A x=0 → ∀ i, off i x=0)
    (hsep : ∀ x, chi x=0 → (∀ i, off i x=0) → x=0) :
    ∃ t : V, chi t=1 ∧ ∀ i, off i t=0 := by
  obtain ⟨t,ht,hat,_⟩ := horizontal hB hn h hc
  have he : chi t ≠ 0 := fun eq => ht (hsep t eq (hz t hat))
  refine ⟨(chi t)⁻¹ • t,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ he],?_⟩
  intro i
  rw [map_smul,hz _ hat,smul_zero]

end
#print axioms trace_zero
#print axioms horizontal
#print axioms sole
end E68.Spine
