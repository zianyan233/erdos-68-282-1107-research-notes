import VertOriginal
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Catalan
namespace E68.Lane
open Finset PowerSeries E68.Vert
noncomputable section
set_option maxHeartbeats 1500000
variable {F G Z : Ser}

def atS (G F : Ser) : Ser := PowerSeries.subst G F

structure Undo (F Z : Ser) : Prop where
  low : F.constantCoeff = 0
  low' : Z.constantCoeff = 0
  out : atS Z F = X
  back : atS F Z = X

theorem inverse (hz : F.constantCoeff = 0) (hn : F.coeff 1 ≠ 0) :
    ∃ Z, Undo F Z := by
  let hu := isUnit_iff_ne_zero.mpr hn
  exact ⟨F.substInvOfIsUnit hu,hz,constantCoeff_substInvOfIsUnit _ hu,
    subst_substInvOfIsUnit_right _ hz hu,subst_substInvOfIsUnit_left _ hz hu⟩

def sub (hz : G.constantCoeff = 0) : Ser →ₐ[ℝ] Ser :=
  PowerSeries.substAlgHom (HasSubst.of_constantCoeff_zero' hz)

theorem ins (hz : G.constantCoeff = 0) (F : Ser) :
    atS G F = sub hz F := (congrFun (coe_substAlgHom
      (HasSubst.of_constantCoeff_zero' hz) (R:=ℝ)) F).symm

theorem toC (hz : G.constantCoeff = 0) (r : ℝ) : sub hz (C r) = C r := by
  rw [←ins];exact subst_C _

theorem toX (hz : G.constantCoeff = 0) : sub hz X = G := by
  rw [←ins];exact subst_X (HasSubst.of_constantCoeff_zero' hz)

theorem Undo.returned (h : Undo F Z) (T : Ser) :
    atS F (atS Z T) = T := by
  unfold atS
  rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' h.low')
    (HasSubst.of_constantCoeff_zero' h.low),show subst F Z = X from h.back,X_subst]

theorem section_at (hz : G.constantCoeff = 0) (T : Ser) (n : ℕ) :
    coeff n (atS G T) = ∑ i ∈ range (n+1), coeff i T * coeff n (G^i) := by
  rw [atS,coeff_subst' (HasSubst.of_constantCoeff_zero' hz)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro i hi
  by_contra hn
  have h : ¬ i ≤ n := by simpa [Nat.lt_succ_iff] using hn
  obtain ⟨W,rfl⟩ := X_dvd_iff.mpr hz
  exact hi (by dsimp only;rw [mul_pow,coeff_X_pow_mul',ite_eq_right h,mul_zero])

theorem leading (hz : G.constantCoeff = 0) (n : ℕ) :
    coeff n (G^n) = (coeff 1 G)^n := by
  obtain ⟨W,rfl⟩ := X_dvd_iff.mpr hz
  rw [mul_pow,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
    coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply,
    coeff_zero_eq_constantCoeff_apply,map_pow]

theorem solve (h : Undo F Z) (h1 : coeff 1 F = 1) (T : Ser) (n : ℕ) :
    coeff n (atS Z T) = coeff n T -
      ∑ i ∈ range n, coeff i (atS Z T) * coeff n (F^i) := by
  have he := section_at h.low (atS Z T) n
  rw [h.returned,sum_range_succ,leading h.low,h1,one_pow,mul_one] at he
  exact eq_sub_of_add_eq' he.symm

#print axioms inverse
#print axioms section_at
#print axioms solve
end
end E68.Lane
