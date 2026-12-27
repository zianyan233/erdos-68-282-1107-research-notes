import MovingCone
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp

/-! 整个正开单纯形的实覆盖判别式。 -/
namespace Erdos1107.Moving

theorem wedge {h b e : ℝ} (hh : 0<h) (he : 0<e) (hu : 3*e ≤ 2*(b-h)) :
    0 < 4*b*(b^2-h^2) - 3*e*(2*b-e)^2 := by
  let d := 2*(b-h)/3
  have hed : e≤d := by dsimp [d];linarith
  have hd := he.trans_le hed
  have hb : 0<b := by linarith
  have hde : 0 ≤ d-e := by linarith
  have h1 : 0<2*b-3*d := by dsimp [d];linarith
  have h2 : 0<2*b-d := by linarith
  have h3 : 0<4*b-3*d := by linarith
  rw [show 4*b*(b^2-h^2) - 3*e*(2*b-e)^2 =
    d^2*(b+2*h)+3*(d-e)*((2*b-d)*(2*b-3*d)+(4*b-3*d)*(d-e)+(d-e)^2) by
     dsimp [d];ring]
  positivity

theorem root {m S R : ℝ} (hm : 0<m) (hs : 0<S) (hr : 0<R) (hrm : R<m) :
    ∃ h : ℝ, 0<h ∧ (m-h^2*S)^3=(m+h^3)^2*R := by
  let t := Real.sqrt (m/S)
  have ht : 0≤t := Real.sqrt_nonneg _
  have he : t^2*S=m := by
    unfold t
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hs.ne']
  let G := fun h : ℝ => (m-h^2*S)^3-(m+h^3)^2*R
  have g : Continuous G := by unfold G;fun_prop
  have ga : 0 < G 0 := by
    have hp : 0<m^2*(m-R) := by have : 0<m-R := by linarith
                                positivity
    dsimp [G]
    linarith
  have gb : G t ≤ 0 := by
    dsimp [G]
    rw [he,sub_self,zero_pow (by decide : 3≠0),zero_sub]
    exact neg_nonpos.mpr (by positivity)
  obtain ⟨h,hh,hz⟩ := intermediate_value_Icc' ht g.continuousOn
    (show 0 ∈ Set.Icc (G t) (G 0) from ⟨gb,ga.le⟩)
  refine ⟨h,lt_of_le_of_ne hh.1 (fun e => ga.ne (e.symm ▸ hz).symm),?_⟩
  exact sub_eq_zero.mp hz

theorem arc {m S R U : ℝ} (hm : 0<m) (hs : 0<S) (hr : 0<R)
    (hrm : R<m) (hu : 0<U) (hU : 3*U ≤ 2*S) :
    ∃ h b w e : ℝ, 0<h ∧ h<b ∧ 0<w ∧ w<1 ∧ 0<e ∧
    m=h^2*(b-h) ∧ R=h^2*b*w^3 ∧ S= -h+b*(1-w) ∧ U=e*(1-w) ∧
    0<4*b*(b^2-h^2)-3*e*(2*b-e)^2 := by
  obtain ⟨h,hh,hg⟩ := root hm hs hr hrm
  let b := (m+h^3)/h^2
  let w := (m-h^2*S)/(m+h^3)
  have hn : 0<m-h^2*S := by
    by_contra! ha
    have hw : (m-h^2*S)^3 ≤ 0 := (by decide : Odd 3).pow_nonpos ha
    rw [hg] at hw
    exact (show 0<(m+h^3)^2*R by positivity).not_ge hw
  have hw : 0<w := div_pos hn (by positivity)
  have hw1 : w<1 := by
    unfold w
    apply (div_lt_one (by positivity : (0:ℝ)<m+h^3)).mpr
    linarith [show 0<h^2*S by positivity,show 0<h^3 by positivity]
  have hb : h^2*b=m+h^3 := mul_div_cancel₀ _ (by positivity)
  have hbh : h<b := by
    have ha : h^2*h<h^2*b := by linarith
    exact lt_of_mul_lt_mul_left ha (by positivity)
  have eq : S= -h+b*(1-w) := by
    have hv : (m+h^3)*w=m-h^2*S := mul_div_cancel₀ _ (by positivity)
    apply mul_left_cancel₀ (by positivity : h^2≠0)
    linear_combination (w-1)*hb+hv
  let e := U/(1-w)
  have hpos : 0<1-w := by linarith
  have he : 0<e := div_pos hu hpos
  have heq : U=e*(1-w) := (div_mul_cancel₀ _ hpos.ne').symm
  refine ⟨h,b,w,e,hh,hbh,hw,hw1,he,by linarith,?_,eq,heq,wedge hh he ?_⟩
  · rw [hb]
    unfold w
    rw [div_pow,hg]
    field_simp
  · apply le_of_mul_le_mul_right _ hpos
    linarith [show 0<h*w by positivity]

#print axioms wedge
#print axioms root
#print axioms arc
end Erdos1107.Moving
